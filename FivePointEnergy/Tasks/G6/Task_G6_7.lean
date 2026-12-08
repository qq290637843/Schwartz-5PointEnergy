module

public import FivePointEnergy.TaskStatements.G6
import FivePointEnergy.Tasks.G6.Batch
import FivePointEnergy.Tasks.G6.Regional
import FivePointEnergy.Tasks.G6.Batches.g5Flat_root0_0022020
import FivePointEnergy.Tasks.G6.Batches.g5Flat_root0_0022031
import FivePointEnergy.Tasks.G6.Batches.g5Flat_root0_0023120
import FivePointEnergy.Tasks.G6.Batches.g5Flat_root0_0023131
import FivePointEnergy.Tasks.G6.Batches.g5Flat_root0_0132031
import FivePointEnergy.Tasks.G6.Batches.g5Flat_root0_0133120
import FivePointEnergy.Tasks.G6.Batches.g5Flat_root0_0133131
import FivePointEnergy.Tasks.G6.Batches.g5Flat_root0_1012020
import FivePointEnergy.Tasks.G6.Batches.g5Flat_root0_1012023
import FivePointEnergy.Tasks.G6.Batches.g5Flat_root0_1012030
import FivePointEnergy.Tasks.G6.Batches.g5Flat_root0_1012031
import FivePointEnergy.Tasks.G6.Batches.g5Flat_root0_1012032
import FivePointEnergy.Tasks.G6.Batches.g5Flat_root0_1013020
import FivePointEnergy.Tasks.G6.Batches.g5Flat_root0_1013031
import FivePointEnergy.Tasks.G6.Batches.g5Flat_root0_1013120
import FivePointEnergy.Tasks.G6.Batches.g5Flat_root0_1013123
import FivePointEnergy.Tasks.G6.Batches.g5Flat_root0_1013131
import FivePointEnergy.Tasks.G6.Batches.g5Flat_root0_1013132
import FivePointEnergy.Tasks.G6.Batches.g5Flat_root0_1022020
import FivePointEnergy.Tasks.G6.Batches.g5Flat_root0_1022030
import FivePointEnergy.Tasks.G6.Batches.g5Flat_root0_1022031
import FivePointEnergy.Tasks.G6.Batches.g5Flat_root0_1022032
import FivePointEnergy.Tasks.G6.Batches.g5Flat_root0_1023020
import FivePointEnergy.Tasks.G6.Batches.g5Flat_root0_1023023
import FivePointEnergy.Tasks.G6.Batches.g5Flat_root0_1023031
import FivePointEnergy.Tasks.G6.Batches.g5Flat_root0_1023032
import FivePointEnergy.Tasks.G6.Batches.g5Flat_root0_1023120
import FivePointEnergy.Tasks.G6.Batches.g5Flat_root0_1023123
import FivePointEnergy.Tasks.G6.Batches.g5Flat_root0_1023130
import FivePointEnergy.Tasks.G6.Batches.g5Flat_root0_1023131
import FivePointEnergy.Tasks.G6.Batches.g5Flat_root0_1023132
import FivePointEnergy.Tasks.G6.Batches.g5Flat_root0_1032031
import FivePointEnergy.Tasks.G6.Batches.g5Flat_root0_1032032
import FivePointEnergy.Tasks.G6.Batches.g5Flat_root0_1033120
import FivePointEnergy.Tasks.G6.Batches.g5Flat_root0_1033131
import FivePointEnergy.Tasks.G6.Batches.g5Flat_root0_1102030
import FivePointEnergy.Tasks.G6.Batches.g5Flat_root0_1102031
import FivePointEnergy.Tasks.G6.Batches.g5Flat_root0_1103020
import FivePointEnergy.Tasks.G6.Batches.g5Flat_root0_1103031
import FivePointEnergy.Tasks.G6.Batches.g5Flat_root0_1103120
import FivePointEnergy.Tasks.G6.Batches.g5Flat_root0_1103131
import FivePointEnergy.Tasks.G6.Batches.g5Flat_root0_1132030
import FivePointEnergy.Tasks.G6.Batches.g5Flat_root0_1132031
import FivePointEnergy.Tasks.G6.Batches.g5Flat_root0_1132032
import FivePointEnergy.Tasks.G6.Batches.g5Flat_root0_1133020
import FivePointEnergy.Tasks.G6.Batches.g5Flat_root0_1133023
import FivePointEnergy.Tasks.G6.Batches.g5Flat_root0_1133031
import FivePointEnergy.Tasks.G6.Batches.g5Flat_root0_1133120
import FivePointEnergy.Tasks.G6.Batches.g5Flat_root0_1133123
import FivePointEnergy.Tasks.G6.Batches.g5Flat_root0_1133130
import FivePointEnergy.Tasks.G6.Batches.g5Flat_root0_1133131
import FivePointEnergy.Tasks.G6.Batches.g5Flat_root0_1133132

/-! G6-7: full-domain strict comparison for `.g5Flat` on `Ω \ Ω₀`. -/

namespace FivePointEnergy.Tasks.G6.Task_G6_7

open FivePointEnergy.G6 FivePointEnergy.TaskStatements.G6
open FivePointEnergy.Tasks.G6.ReducedCoverage

private theorem batch_append {p : PotentialId} {root : Block} {xs ys : List (List (Fin 4))}
    (hx : BatchComparison p root xs) (hy : BatchComparison p root ys) :
    BatchComparison p root (xs ++ ys) := fun path hm =>
  (List.mem_append.mp hm).elim (hx path) (hy path)

private def numericalPaths : List (List (Fin 4)) :=
  [[0, 0, 2, 2, 0, 2, 0], [0, 0, 2, 2, 0, 3, 1], [0, 0, 2, 3, 1, 2, 0], [0, 0, 2, 3, 1, 3, 1], [0, 1, 3, 2, 0, 3, 1], [0, 1, 3, 3, 1, 2, 0], [0, 1, 3, 3, 1, 3, 1], [1, 0, 1, 2, 0, 2, 0], [1, 0, 1, 2, 0, 2, 3], [1, 0, 2, 2, 0, 2, 3], [1, 0, 3, 2, 0, 2, 0], [1, 0, 3, 2, 0, 2, 3], [1, 0, 1, 2, 0, 3, 0], [1, 0, 1, 2, 0, 3, 1], [1, 0, 1, 2, 0, 3, 2], [1, 0, 1, 3, 1, 3, 0], [1, 0, 1, 3, 0, 2, 0], [1, 0, 1, 3, 0, 3, 1], [1, 0, 1, 3, 1, 2, 0], [1, 0, 1, 3, 1, 2, 3], [1, 0, 1, 3, 1, 3, 1], [1, 0, 1, 3, 1, 3, 2], [1, 0, 2, 2, 0, 2, 0], [1, 0, 2, 2, 0, 3, 0], [1, 0, 2, 2, 0, 3, 1], [1, 0, 2, 2, 0, 3, 2], [1, 0, 2, 3, 0, 2, 0], [1, 0, 2, 3, 0, 2, 3], [1, 0, 2, 3, 0, 3, 1], [1, 0, 2, 3, 0, 3, 2], [1, 0, 2, 3, 1, 2, 0], [1, 0, 2, 3, 1, 2, 3], [1, 0, 2, 3, 1, 3, 0], [1, 0, 2, 3, 1, 3, 1], [1, 0, 2, 3, 1, 3, 2], [1, 0, 3, 2, 0, 3, 1], [1, 0, 3, 2, 0, 3, 2], [1, 0, 3, 3, 1, 2, 3], [1, 0, 3, 3, 1, 3, 2], [1, 0, 3, 3, 1, 2, 0], [1, 0, 3, 3, 1, 3, 1], [1, 1, 0, 2, 0, 3, 0], [1, 1, 0, 2, 0, 3, 2], [1, 1, 0, 3, 1, 3, 0], [1, 1, 0, 2, 0, 3, 1], [1, 1, 0, 3, 0, 2, 0], [1, 1, 0, 3, 0, 3, 1], [1, 1, 0, 3, 1, 2, 3], [1, 1, 0, 3, 1, 3, 2], [1, 1, 0, 3, 1, 2, 0], [1, 1, 0, 3, 1, 3, 1], [1, 1, 3, 2, 0, 3, 0], [1, 1, 3, 2, 0, 3, 1], [1, 1, 3, 2, 0, 3, 2], [1, 1, 3, 3, 0, 2, 0], [1, 1, 3, 3, 0, 2, 3], [1, 1, 3, 3, 0, 3, 2], [1, 1, 3, 3, 0, 3, 1], [1, 1, 3, 3, 1, 2, 0], [1, 1, 3, 3, 1, 2, 3], [1, 1, 3, 3, 1, 3, 0], [1, 1, 3, 3, 1, 3, 1], [1, 1, 3, 3, 1, 3, 2]]

private theorem numericalComparison : BatchComparison .g5Flat initial numericalPaths :=
  (batch_append Batches.g5Flat_root0_0022020.proof
    (batch_append Batches.g5Flat_root0_0022031.proof
    (batch_append Batches.g5Flat_root0_0023120.proof
    (batch_append Batches.g5Flat_root0_0023131.proof
    (batch_append Batches.g5Flat_root0_0132031.proof
    (batch_append Batches.g5Flat_root0_0133120.proof
    (batch_append Batches.g5Flat_root0_0133131.proof
    (batch_append Batches.g5Flat_root0_1012020.proof
    (batch_append Batches.g5Flat_root0_1012023.proof
    (batch_append Batches.g5Flat_root0_1012030.proof
    (batch_append Batches.g5Flat_root0_1012031.proof
    (batch_append Batches.g5Flat_root0_1012032.proof
    (batch_append Batches.g5Flat_root0_1013020.proof
    (batch_append Batches.g5Flat_root0_1013031.proof
    (batch_append Batches.g5Flat_root0_1013120.proof
    (batch_append Batches.g5Flat_root0_1013123.proof
    (batch_append Batches.g5Flat_root0_1013131.proof
    (batch_append Batches.g5Flat_root0_1013132.proof
    (batch_append Batches.g5Flat_root0_1022020.proof
    (batch_append Batches.g5Flat_root0_1022030.proof
    (batch_append Batches.g5Flat_root0_1022031.proof
    (batch_append Batches.g5Flat_root0_1022032.proof
    (batch_append Batches.g5Flat_root0_1023020.proof
    (batch_append Batches.g5Flat_root0_1023023.proof
    (batch_append Batches.g5Flat_root0_1023031.proof
    (batch_append Batches.g5Flat_root0_1023032.proof
    (batch_append Batches.g5Flat_root0_1023120.proof
    (batch_append Batches.g5Flat_root0_1023123.proof
    (batch_append Batches.g5Flat_root0_1023130.proof
    (batch_append Batches.g5Flat_root0_1023131.proof
    (batch_append Batches.g5Flat_root0_1023132.proof
    (batch_append Batches.g5Flat_root0_1032031.proof
    (batch_append Batches.g5Flat_root0_1032032.proof
    (batch_append Batches.g5Flat_root0_1033120.proof
    (batch_append Batches.g5Flat_root0_1033131.proof
    (batch_append Batches.g5Flat_root0_1102030.proof
    (batch_append Batches.g5Flat_root0_1102031.proof
    (batch_append Batches.g5Flat_root0_1103020.proof
    (batch_append Batches.g5Flat_root0_1103031.proof
    (batch_append Batches.g5Flat_root0_1103120.proof
    (batch_append Batches.g5Flat_root0_1103131.proof
    (batch_append Batches.g5Flat_root0_1132030.proof
    (batch_append Batches.g5Flat_root0_1132031.proof
    (batch_append Batches.g5Flat_root0_1132032.proof
    (batch_append Batches.g5Flat_root0_1133020.proof
    (batch_append Batches.g5Flat_root0_1133023.proof
    (batch_append Batches.g5Flat_root0_1133031.proof
    (batch_append Batches.g5Flat_root0_1133120.proof
    (batch_append Batches.g5Flat_root0_1133123.proof
    (batch_append Batches.g5Flat_root0_1133130.proof
    (batch_append Batches.g5Flat_root0_1133131.proof
    Batches.g5Flat_root0_1133132.proof)))))))))))))))))))))))))))))))))))))))))))))))))))

private def checkLeaves (r : Region) : Partition → Block → (List (Fin 4) → List (Fin 4)) → Bool
  | .leaf, b, k =>
    let path := k []
    !(r.retains path) || Regional.check .g5Flat b || decide (path ∈ numericalPaths)
  | .bisect i l rt, b, k =>
    checkLeaves r l (xChild b (i == 1)) (fun p => k (0 :: p)) &&
    checkLeaves r rt (xChild b (i != 1)) (fun p => k (1 :: p))
  | .quarter i sw se ne nw, b, k =>
    checkLeaves r sw (quadChild b i false false) (fun p => k (0 :: p)) &&
    checkLeaves r se (quadChild b i true false) (fun p => k (1 :: p)) &&
    checkLeaves r ne (quadChild b i true true) (fun p => k (2 :: p)) &&
    checkLeaves r nw (quadChild b i false true) (fun p => k (3 :: p))

private theorem checkLeaves_sound {r : Region} {part : Partition} {b leaf : Block}
    {k : List (Fin 4) → List (Fin 4)} {path : List (Fin 4)}
    (hc : checkLeaves r part b k = true)
    (hd : part.leafBlock b path = some leaf) :
    (!(r.retains (k path)) || Regional.check .g5Flat leaf || decide (k path ∈ numericalPaths)) = true := by
  induction part generalizing b k path with
  | leaf =>
    cases path with
    | nil =>
      simp only [Partition.leafBlock, Option.some.injEq] at hd
      subst hd
      simpa [checkLeaves] using hc
    | cons d rest => simp [Partition.leafBlock] at hd
  | bisect i l rt ihl ihr =>
    cases path with
    | nil => simp [Partition.leafBlock] at hd
    | cons d rest =>
      simp only [checkLeaves, Bool.and_eq_true] at hc
      simp only [Partition.leafBlock] at hd
      split_ifs at hd with h0 h1
      · subst h0; exact ihl (k := fun p => k (0 :: p)) hc.1 hd
      · subst h1; exact ihr (k := fun p => k (1 :: p)) hc.2 hd
  | quarter i sw se ne nw ih0 ih1 ih2 ih3 =>
    cases path with
    | nil => simp [Partition.leafBlock] at hd
    | cons d rest =>
      simp only [checkLeaves, Bool.and_eq_true] at hc
      simp only [Partition.leafBlock] at hd
      split_ifs at hd with h0 h1 h2
      · subst h0; exact ih0 (k := fun p => k (0 :: p)) hc.1.1.1 hd
      · subst h1; exact ih1 (k := fun p => k (1 :: p)) hc.1.1.2 hd
      · subst h2; exact ih2 (k := fun p => k (2 :: p)) hc.1.2 hd
      · have h3 : d = 3 := by omega
        subst h3; exact ih3 (k := fun p => k (3 :: p)) hc.2 hd

private theorem covers_near :
    checkLeaves .near preliminaryPartition Region.near.root id = true := by
  decide +kernel

private theorem covers_ordinaryLower :
    checkLeaves .ordinaryLower preliminaryPartition Region.ordinaryLower.root id = true := by
  decide +kernel

private theorem retained_of_covers {r : Region} (hr_root : r.root = initial)
    (hc : checkLeaves r preliminaryPartition r.root id = true) : RetainedComparisons .g5Flat r := by
  apply Regional.retained_of_remaining
  intro path b hd hret hchk
  have hs := checkLeaves_sound hc hd
  simp only [Region.retains, hd] at hret
  simp only [hret, hchk, id_eq, Bool.not_true, Bool.false_or, decide_eq_true_eq] at hs
  exact numericalComparison.at_path hs (hr_root ▸ hd)

/-- Strict comparison for `.g5Flat` throughout `Ω \ Ω₀`. -/
public theorem proof : FullDomainComparison .g5Flat :=
  Regional.fullDomain_of_two_blocks .g5Flat
    (strictOnBlock_of_retained (retained_of_covers rfl covers_near))
    (strictOnBlock_of_retained (retained_of_covers rfl covers_ordinaryLower))

end FivePointEnergy.Tasks.G6.Task_G6_7
