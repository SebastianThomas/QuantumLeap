#!/usr/bin/env bash
# Lint Lean files: whitespace checks, then elaborate each file with Mathlib's
# style linters enabled. Fails on any error or warning except `sorry`.
#
#   scripts/lint.sh               # all project .lean files
#   scripts/lint.sh FILE...       # only these files
#   NO_SORRY=1 scripts/lint.sh    # also fail on `sorry`
set -uo pipefail
cd "$(git rev-parse --show-toplevel)"

# Mathlib's linter set, minus the Mathlib-specific copyright-header check.
LEAN_ARGS=(-Dweak.linter.mathlibStandardSet=true -Dweak.linter.style.header=false)

if [ $# -eq 0 ]; then
  set -- $(git ls-files --cached --others --exclude-standard '*.lean')
fi
# Git exports these inside hooks; they would leak into Lake's git calls on .lake/packages.
unset GIT_DIR GIT_INDEX_FILE GIT_WORK_TREE

status=0
for f in "$@"; do
  [ -f "$f" ] || continue
  case "$f" in *.lean) ;; *) continue ;; esac

  if grep -nE '[[:blank:]]+$' "$f" | sed "s|^|$f:|;s|$| <- trailing whitespace|" | grep .; then status=1; fi
  if grep -n $'\t' "$f" | sed "s|^|$f:|;s|$| <- tab character|" | grep .; then status=1; fi
  if grep -q $'\r' "$f"; then echo "$f: CRLF line endings"; status=1; fi
  if [ -s "$f" ] && [ -n "$(tail -c 1 "$f")" ]; then echo "$f: missing final newline"; status=1; fi

  out=$(lake lean "$f" -- "${LEAN_ARGS[@]}" 2>&1)
  lean_status=$?
  diagnostics=$(printf '%s\n' "$out" | grep -E '^[^ ]+:[0-9]+:[0-9]+: (error|warning)')
  if [ -z "${NO_SORRY:-}" ]; then
    blocking=$(printf '%s\n' "$diagnostics" | grep -v 'declaration uses `sorry`')
  else
    blocking=$diagnostics
  fi
  if [ $lean_status -ne 0 ] || [ -n "$blocking" ]; then
    printf '%s\n' "$out"
    status=1
  elif [ -n "$diagnostics" ]; then
    printf '%s\n' "$diagnostics"   # only `sorry` warnings: show, don't fail
  fi
done

[ $status -eq 0 ] && echo "lint: ok ($# file(s))" || echo "lint: FAILED"
exit $status
