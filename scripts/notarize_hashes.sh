#!/bin/sh
# notarize_hashes.sh — compute SHA256SUMS and attempt optional notarization.
#
# POSIX sh. This script itself requires no network:
#   (a) it always computes SHA256SUMS over the paths it is given;
#   (b) it attempts OpenTimestamps ("ots stamp") ONLY if `ots` is on PATH;
#   (c) it attempts a signed git tag ONLY if git is available, the current
#       directory is inside a git working tree, and a signing key is available.
# Optional steps degrade gracefully and the script prints exactly what it did
# and what it skipped. It never creates or claims a timestamp it did not obtain.
#
# Usage: sh scripts/notarize_hashes.sh PATH [PATH ...]
# Writes SHA256SUMS in the current working directory. A directory argument is
# walked recursively (excluding .git and SHA256SUMS / SHA256SUMS.ots).
# Note: a signed git tag points at the current HEAD commit. Commit SHA256SUMS
# first if the tag should cover it.

set -u

usage() {
  echo "usage: sh scripts/notarize_hashes.sh PATH [PATH ...]"
  echo "  Hashes the given files (or all regular files under a given directory)."
  echo "  Writes SHA256SUMS in the current directory."
}

if [ "$#" -lt 1 ]; then
  usage >&2
  exit 2
fi

OUT="SHA256SUMS"

if command -v shasum >/dev/null 2>&1; then
  HASHER="shasum"
elif command -v sha256sum >/dev/null 2>&1; then
  HASHER="sha256sum"
else
  echo "ERROR: neither shasum nor sha256sum is available; cannot compute SHA-256." >&2
  exit 1
fi

RUN_UTC="$(date -u +%Y-%m-%dT%H:%M:%SZ 2>/dev/null || echo unknown)"
echo "notarize_hashes.sh — started ${RUN_UTC} UTC (local clock reading; NOT a trusted timestamp)"
echo "[sha256] hasher: ${HASHER}"

TMP_LIST="$(mktemp "${TMPDIR:-/tmp}/notarize-list.XXXXXX")" || { echo "ERROR: mktemp failed" >&2; exit 1; }
TMP_OUT="$(mktemp "${TMPDIR:-/tmp}/notarize-out.XXXXXX")" || { rm -f "$TMP_LIST"; echo "ERROR: mktemp failed" >&2; exit 1; }
TMP_SORT="$(mktemp "${TMPDIR:-/tmp}/notarize-sort.XXXXXX")" || { rm -f "$TMP_LIST" "$TMP_OUT"; echo "ERROR: mktemp failed" >&2; exit 1; }
cleanup() { rm -f "$TMP_LIST" "$TMP_OUT" "$TMP_SORT"; }
trap cleanup EXIT HUP INT TERM

collect_files() {
  p="$1"
  if [ -f "$p" ]; then
    printf '%s\n' "$p"
  elif [ -d "$p" ]; then
    d="$p"
    while [ "${d%/}" != "$d" ] && [ "$d" != "/" ]; do d="${d%/}"; done
    (
      cd "$d" || exit 1
      find . -type f ! -path './.git/*' ! -name 'SHA256SUMS' ! -name 'SHA256SUMS.ots' | LC_ALL=C sort | while IFS= read -r rel; do
        rel="${rel#./}"
        if [ "$d" = "." ]; then
          printf '%s\n' "$rel"
        else
          printf '%s/%s\n' "$d" "$rel"
        fi
      done
    )
  else
    echo "ERROR: path not found: $p" >&2
    return 1
  fi
}

for arg in "$@"; do
  collect_files "$arg" >> "$TMP_LIST" || exit 1
done

LC_ALL=C sort -u "$TMP_LIST" > "$TMP_SORT" || { echo "ERROR: sort failed" >&2; exit 1; }

count=0
: > "$TMP_OUT"
while IFS= read -r f; do
  [ -n "$f" ] || continue
  case "$f" in
    -*) hf="./$f" ;;
    *) hf="$f" ;;
  esac
  if [ "$HASHER" = "sha256sum" ]; then
    h="$(sha256sum -- "$hf" 2>/dev/null | awk '{print $1}')"
  else
    h="$(shasum -a 256 -- "$hf" 2>/dev/null | awk '{print $1}')"
  fi
  if [ -z "$h" ]; then
    echo "ERROR: failed to hash: $f" >&2
    exit 1
  fi
  printf '%s  %s\n' "$h" "$f" >> "$TMP_OUT"
  echo "[sha256] hashed: $f ($h)"
  count=$((count + 1))
done < "$TMP_SORT"

if [ "$count" -eq 0 ]; then
  echo "ERROR: no files were hashed; ${OUT} was not written." >&2
  exit 1
fi

mv "$TMP_OUT" "$OUT" || { echo "ERROR: could not write ${OUT}" >&2; exit 1; }
echo "[sha256] DID: wrote ${OUT} with ${count} entries (sorted paths; format: '<sha256>  <path>')."

echo ""
if command -v ots >/dev/null 2>&1; then
  echo "[ots] found on PATH; attempting: ots stamp ${OUT}"
  if ots stamp "$OUT"; then
    if [ -f "${OUT}.ots" ]; then
      echo "[ots] DID: OpenTimestamps proof written to ${OUT}.ots (pending calendar confirmation; upgrade later with 'ots upgrade')."
    else
      echo "[ots] WARNING: 'ots stamp' exited 0 but ${OUT}.ots was not found; treat this timestamp as NOT obtained."
    fi
  else
    echo "[ots] FAILED: 'ots stamp' returned non-zero (e.g. no network or calendar unavailable). No OpenTimestamps proof was created by this run."
  fi
else
  echo "[ots] SKIPPED: 'ots' was not found on PATH. No OpenTimestamps proof was created or claimed."
fi

echo ""
if ! command -v git >/dev/null 2>&1; then
  echo "[git] SKIPPED: 'git' was not found on PATH. No signed tag was created."
elif ! git rev-parse --is-inside-work-tree >/dev/null 2>&1; then
  echo "[git] SKIPPED: current directory is not inside a git working tree. No signed tag was created."
else
  KEY_SOURCE=""
  SIGNING_KEY="$(git config --get user.signingkey 2>/dev/null || true)"
  if [ -n "$SIGNING_KEY" ]; then
    KEY_SOURCE="git user.signingkey is configured"
  elif command -v gpg >/dev/null 2>&1 && gpg --list-secret-keys --with-colons 2>/dev/null | grep -q '^sec:'; then
    KEY_SOURCE="an OpenPGP secret key is present"
  fi
  if [ -z "$KEY_SOURCE" ]; then
    echo "[git] SKIPPED: no signing key detected (no git user.signingkey configured and no OpenPGP secret key found). No signed tag was created."
  else
    TAG="notarize-$(date -u +%Y%m%dT%H%M%SZ)"
    if git rev-parse -q --verify "refs/tags/$TAG" >/dev/null 2>&1; then
      echo "[git] SKIPPED: tag ${TAG} already exists. No signed tag was created."
    else
      echo "[git] signing key available (${KEY_SOURCE}); attempting: git tag -s ${TAG}"
      if git tag -s "$TAG" -m "Notarization tag created by scripts/notarize_hashes.sh on ${RUN_UTC} UTC over SHA256SUMS (local clock; not a trusted timestamp)."; then
        echo "[git] DID: created signed tag ${TAG} at $(git rev-parse --short HEAD 2>/dev/null || echo HEAD)."
        echo "[git] NOTE: the tag points to the current HEAD commit; commit ${OUT} first if the tag should cover it."
      else
        echo "[git] FAILED: 'git tag -s' returned non-zero (signing may have been refused or failed). No signed tag was created."
      fi
    fi
  fi
fi

echo ""
echo "notarize_hashes.sh — finished. Only steps marked DID were performed; steps marked SKIPPED or FAILED did not happen."
exit 0
