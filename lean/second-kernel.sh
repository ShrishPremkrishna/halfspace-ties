#!/bin/bash
# second-kernel.sh : after check.sh, two kernels written independently of Lean's read the final theorems with everything they use, mathlib included.
# leanexport, con-leche and nanoda_bin come with the Lean toolchain. The first run also compares with Challenge.lean, which states definitions and theorems with mathlib alone;
# Separate controls change 1/3000 to 1/2999 and 1/45000000 to 1/44999999.
# Controls change 2 / π to 3 / π, change only the explicit threshold bound to 4 / π, weaken the strict flat conclusion, or change only the affine conclusion of the reduction.
# A fifth control changes only the explicit regular-part cutoff.
# Further controls change the tie formula, the seven-bit input, the slice bound and the exact weight.
cd "$(dirname "$0")" || exit 1; P=$(cd "${LEAN_PACKAGE_DIR:-.lake/packages}" && pwd) || exit 1; export PATH=$HOME/.elan/toolchains/$(sed 's|/|--|;s|:|---|' lean-toolchain)/bin:$PATH
[ -f .out/Half/Audit.olean ] || { echo "FAIL: run check.sh first"; exit 1; }
F="-DrelaxedAutoImplicit=false -DmaxSynthPendingDepth=3"
LM=; for d in "$P"/*/; do LM=$LM:$d.lake/build/lib/lean; done; LM=${LM#:}; O=.out/second; mkdir -p $O/ch $O/bad $O/explicit $O/flat $O/reduction
C="Halfspace.large_coefficients Halfspace.exists_large Halfspace.regular_halfspaces Halfspace.regular_halfspaces_threshold Halfspace.exists_regular Halfspace.regular_halfspaces_explicit Halfspace.regular_halfspaces_threshold_explicit Halfspace.flat_threshold Halfspace.flat_radius Halfspace.flat_example Halfspace.bounded_dimension_reduction"
C="$C Halfspace.large_coefficients_explicit Halfspace.exists_large_explicit Halfspace.regular_halfspaces_3000 Halfspace.regular_halfspaces_threshold_3000 Halfspace.large_coefficients_3000 Halfspace.exists_large_3000"
C="$C Halfspace.majority_on_ties Halfspace.majority_on_ties_limit Halfspace.majority_on_ties_excess Halfspace.uncovered_seven"
C="$C Halfspace.homogeneous_mean_zero Halfspace.odd_majority_weight Halfspace.odd_majority_limit Halfspace.even_majority_weight Halfspace.even_majority_deficit Halfspace.odd_majority_decreasing Halfspace.tie_gap_bounds Halfspace.tie_gap_limit Halfspace.slice_deficit Halfspace.regular_dimension Halfspace.large_dimension Halfspace.unspecified_dimension Halfspace.seven_weight"
sed 's|2 / π|3 / π|' Challenge.lean > $O/bad/Challenge.lean
sed '/^theorem regular_halfspaces_threshold_explicit /,/^$/s|2 / π|4 / π|' Challenge.lean > $O/explicit/Challenge.lean
cmp -s Challenge.lean $O/explicit/Challenge.lean && { echo "FAIL: explicit control unchanged"; exit 1; }
sed '/^theorem flat_threshold /,/^$/s|2 / π <|2 / π ≤|' Challenge.lean > $O/flat/Challenge.lean
cmp -s Challenge.lean $O/flat/Challenge.lean && { echo "FAIL: flat control unchanged"; exit 1; }
sed '/^theorem bounded_dimension_reduction /,/^$/s|2 / π ≤ (Ex f)|4 / π ≤ (Ex f)|' Challenge.lean > $O/reduction/Challenge.lean
cmp -s Challenge.lean $O/reduction/Challenge.lean && { echo "FAIL: reduction control unchanged"; exit 1; }
LEAN_PATH=$LM lean $F -o $O/reduction/Challenge.olean $O/reduction/Challenge.lean > /dev/null &&
  LEAN_PATH=$PWD/$O/reduction:$LM leanexport Challenge -- $C > $O/reduction.ndjson &&
  LEAN_PATH=$LM lean $F -o $O/flat/Challenge.olean $O/flat/Challenge.lean > /dev/null &&
  LEAN_PATH=$PWD/$O/flat:$LM leanexport Challenge -- $C > $O/flat.ndjson &&
  LEAN_PATH=$LM lean $F -o $O/explicit/Challenge.olean $O/explicit/Challenge.lean > /dev/null &&
  LEAN_PATH=$PWD/$O/explicit:$LM leanexport Challenge -- $C > $O/explicit.ndjson &&
  LEAN_PATH=$LM lean $F -o $O/ch/Challenge.olean Challenge.lean > /dev/null && LEAN_PATH=$LM lean $F -o $O/bad/Challenge.olean $O/bad/Challenge.lean > /dev/null &&
  LEAN_PATH=$PWD/$O/ch:$LM leanexport Challenge -- $C > $O/challenge.ndjson && LEAN_PATH=$PWD/$O/bad:$LM leanexport Challenge -- $C > $O/bad.ndjson &&
  LEAN_PATH=$PWD/.out:$LM leanexport Half.Audit -- $C > $O/all.ndjson || { echo "FAIL: export"; exit 1; }
ls -l $O/all.ndjson | awk '{printf "export: %.1f GB\n", $5 / 1e9}'
echo "{\"export_file_path\": \"$PWD/$O/all.ndjson\", \"use_stdin\": false, \"permitted_axioms\": [\"propext\",\"Classical.choice\",\"Quot.sound\"], \"unpermitted_axiom_hard_error\": true, \"nat_extension\": true, \"string_extension\": true, \"num_threads\": ${JOBS:-2}}" > $O/nanoda.json
con-leche --jobs=${JOBS:-2} --compare $O/challenge.ndjson $O/all.ndjson 2>&1 | tee $O/first.txt; [ ${PIPESTATUS[0]} = 0 ] || { echo "FAIL: con-leche"; exit 1; }
for t in $C; do grep -qF "theorem $t justified by the solution" $O/first.txt || { echo "FAIL: con-leche did not compare $t"; exit 1; }; done   # an empty challenge would be accepted
nanoda_bin $O/nanoda.json || { echo "FAIL: nanoda"; exit 1; }; echo "nanoda accepts"
con-leche --trusted --jobs=${JOBS:-2} --compare $O/bad.ndjson $O/all.ndjson > $O/bad.txt 2>&1 && { echo "FAIL: the control was accepted"; exit 1; }
echo "control refused: $(grep -v '^ *$' $O/bad.txt | tail -1 | cut -c1-300)"
con-leche --trusted --jobs=${JOBS:-2} --compare $O/explicit.ndjson $O/all.ndjson > $O/explicit.txt 2>&1 && { echo "FAIL: the explicit control was accepted"; exit 1; }
grep -qF 'regular_halfspaces_threshold_explicit' $O/explicit.txt || { echo "FAIL: explicit control did not identify the changed theorem"; tail $O/explicit.txt; exit 1; }
echo "explicit control refused: $(grep -v '^ *$' $O/explicit.txt | tail -1 | cut -c1-300)"
con-leche --trusted --jobs=${JOBS:-2} --compare $O/flat.ndjson $O/all.ndjson > $O/flat.txt 2>&1 && { echo "FAIL: the flat control was accepted"; exit 1; }
grep -qF 'Halfspace.flat_threshold' $O/flat.txt || { echo "FAIL: flat control did not identify the changed theorem"; tail $O/flat.txt; exit 1; }
echo "flat control refused: $(grep -v '^ *$' $O/flat.txt | tail -1 | cut -c1-300)"
con-leche --trusted --jobs=${JOBS:-2} --compare $O/reduction.ndjson $O/all.ndjson > $O/reduction.txt 2>&1 && { echo "FAIL: the reduction control was accepted"; exit 1; }
grep -qF 'Halfspace.bounded_dimension_reduction' $O/reduction.txt || { echo "FAIL: reduction control did not identify the changed theorem"; tail $O/reduction.txt; exit 1; }
echo "reduction control refused: $(grep -v '^ *$' $O/reduction.txt | tail -1 | cut -c1-300)"
# Weaken only the regular-part hypothesis from 10^(-21) to 10^(-20).
mkdir -p $O/large
sed '/^theorem large_coefficients_explicit /,/^theorem exists_large_explicit /s|21 [*] σ|20 * σ|' Challenge.lean > $O/large/Challenge.lean
cmp -s Challenge.lean $O/large/Challenge.lean && { echo "FAIL: large control unchanged"; exit 1; }
LEAN_PATH=$LM lean $F -o $O/large/Challenge.olean $O/large/Challenge.lean > /dev/null &&
  LEAN_PATH=$PWD/$O/large:$LM leanexport Challenge -- $C > $O/large.ndjson || { echo "FAIL: large control export"; exit 1; }
con-leche --trusted --jobs=${JOBS:-2} --compare $O/large.ndjson $O/all.ndjson > $O/large.txt 2>&1 && { echo "FAIL: the large control was accepted"; exit 1; }
grep -qF 'large_coefficients_explicit' $O/large.txt || { echo "FAIL: large control did not identify the changed theorem"; tail $O/large.txt; exit 1; }
echo "large control refused: $(grep -v '^ *$' $O/large.txt | tail -1 | cut -c1-300)"
mkdir -p $O/cutoff
sed '/^theorem regular_halfspaces_threshold_3000 /,/^$/s|1 / 3000|1 / 2999|' Challenge.lean > $O/cutoff/Challenge.lean
cmp -s Challenge.lean $O/cutoff/Challenge.lean && { echo "FAIL: cutoff control unchanged"; exit 1; }
LEAN_PATH=$LM lean $F -o $O/cutoff/Challenge.olean $O/cutoff/Challenge.lean > /dev/null &&
  LEAN_PATH=$PWD/$O/cutoff:$LM leanexport Challenge -- $C > $O/cutoff.ndjson || { echo "FAIL: cutoff control export"; exit 1; }
con-leche --trusted --jobs=${JOBS:-2} --compare $O/cutoff.ndjson $O/all.ndjson > $O/cutoff.txt 2>&1 && { echo "FAIL: the cutoff control was accepted"; exit 1; }
grep -qF 'regular_halfspaces_threshold_3000' $O/cutoff.txt || { echo "FAIL: cutoff control did not identify the changed theorem"; tail $O/cutoff.txt; exit 1; }
echo "cutoff control refused: $(grep -v '^ *$' $O/cutoff.txt | tail -1 | cut -c1-300)"
mkdir -p $O/part
sed '/^theorem large_coefficients_3000 /,/^$/s|1 / 45000000|1 / 44999999|' Challenge.lean > $O/part/Challenge.lean
cmp -s Challenge.lean $O/part/Challenge.lean && { echo "FAIL: part control unchanged"; exit 1; }
LEAN_PATH=$LM lean $F -o $O/part/Challenge.olean $O/part/Challenge.lean > /dev/null &&
  LEAN_PATH=$PWD/$O/part:$LM leanexport Challenge -- $C > $O/part.ndjson || { echo "FAIL: part control export"; exit 1; }
con-leche --trusted --jobs=${JOBS:-2} --compare $O/part.ndjson $O/all.ndjson > $O/part.txt 2>&1 && { echo "FAIL: the part control was accepted"; exit 1; }
grep -qF 'large_coefficients_3000' $O/part.txt || { echo "FAIL: part control did not identify the changed theorem"; tail $O/part.txt; exit 1; }
echo "part control refused: $(grep -v '^ *$' $O/part.txt | tail -1 | cut -c1-300)"
for test in ties seven gap weight; do
  mkdir -p "$O/$test"
  if [ "$test" = ties ]; then
    name=Halfspace.majority_on_ties
    sed '/^theorem majority_on_ties /,/^$/s|n + q [*] tieProb|n + 2 * q * tieProb|' Challenge.lean > "$O/$test/Challenge.lean"
  elif [ "$test" = seven ]; then
    name=Halfspace.uncovered_seven
    sed '/^theorem uncovered_seven /,/^$/s|4,3,2,2,2,1,1|5,3,2,2,2,1,1|' Challenge.lean > "$O/$test/Challenge.lean"
  elif [ "$test" = gap ]; then
    name=Halfspace.tie_gap_bounds
    sed '/^theorem tie_gap_bounds /,/^$/s|0.55|0.54|' Challenge.lean > "$O/$test/Challenge.lean"
  else
    name=Halfspace.seven_weight
    sed '/^theorem seven_weight /,/^$/s|173 / 256|172 / 256|' Challenge.lean > "$O/$test/Challenge.lean"
  fi
  cmp -s Challenge.lean "$O/$test/Challenge.lean" && { echo "FAIL: $test control unchanged"; exit 1; }
  LEAN_PATH=$LM lean $F -o "$O/$test/Challenge.olean" "$O/$test/Challenge.lean" > /dev/null &&
    LEAN_PATH=$PWD/$O/$test:$LM leanexport Challenge -- $C > "$O/$test.ndjson" || { echo "FAIL: $test control export"; exit 1; }
  con-leche --trusted --jobs=${JOBS:-2} --compare "$O/$test.ndjson" "$O/all.ndjson" > "$O/$test.txt" 2>&1 && { echo "FAIL: the $test control was accepted"; exit 1; }
  grep -qF "axiom $name is not justified" "$O/$test.txt" || { echo "FAIL: $test control did not identify $name"; tail "$O/$test.txt"; exit 1; }
  echo "$test control refused: $(grep -v '^ *$' "$O/$test.txt" | tail -1 | cut -c1-300)"
done
rm -rf $O; echo "OK: both kernels accept, and these are the statements of Challenge.lean: $C"
