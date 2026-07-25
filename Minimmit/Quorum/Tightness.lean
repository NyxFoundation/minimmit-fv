import Mathlib.Data.Finset.Fin
import Mathlib.Data.Fintype.Card
import Mathlib.Order.Interval.Finset.Nat
import Minimmit.Basic

set_option autoImplicit false

/-!
# Tightness of the `n ≥ 5f + 1` fault bound

Everywhere else in this development `5*f + 1 ≤ n` is threaded as a
*sufficient* hypothesis. This file shows in what sense the bound is
*necessary* — and, just as importantly, in what sense it is **not**.

**What is not tight: quorum intersection.** One might expect
`quorum_intersect_correct` (an L-quorum and an M-quorum share a correct
processor) to be the consumer of `5f + 1 ≤ n`. It is not. The
inclusion–exclusion bound gives
`|L ∩ Q| ≥ (n − f) + (2f + 1) − n = f + 1`, which is *independent of `n`*:
the `n`s cancel. `quorum_intersect_lower_bound` and
`quorum_intersect_correct_unconditional` below prove the intersection
property with **no** fault-bound hypothesis at all, so no choice of `n`
relative to `f` can ever break it. Single-quorum intersection is not the
binding constraint of Minimmit's `5f + 1`.

**What is tight: the Lemma 5.9 nullify-counting step.** In
`lemma_5_9_core` (`Minimmit/Responsiveness/Lemma5_9.lean`), a correct voter
`q` for a view-`v` block `b` must be forced to send `nullify(v)`. The
correct set `C` has `|C| ≥ n − f`; the correct voters `V ⊆ C` for `b`
number at most `2f` (else an M-notarisation for `b` assembles and `q`
advances that way); the remaining correct processors `W = C \ V` supply the
qualifying messages of lines 24–28, and the proof needs
`|W| ≥ (n − f) − 2f = n − 3f ≥ 2f + 1 = mQuorum f` — i.e. exactly
`n ≥ 5f + 1`, consumed with equality. `liveness_counting_holds` states the
positive direction explicitly; `liveness_counting_fails` shows the count
comes up short at `n = 5f`; and `lemma_5_9_counting_tight` exhibits concrete
`Finset` witnesses over `Fin (5 * f)` realizing the failure: a Byzantine set
of size `f` and a balanced vote split under which *neither* branch of the
counting argument can fire — the voters for `b` are one short of an
M-notarisation *and* the qualifying-message set is one short of the nullify
threshold.

**What is out of scope.** These are tightness results for the *counting
step*, not a protocol-level impossibility proof: we do not construct a full
Algorithm 1 execution at `n = 5f` in which liveness or consistency actually
fails (that would require an adversary schedule over the whole
`StateView`/`Execution` interface). What is machine-checked here is that the
specific arithmetic inequality on which `lemma_5_9_core` pivots is satisfied
iff `n ≥ 5f + 1`, together with set-level witnesses showing the counting
argument itself — as structured in the paper's proof — has no slack.
-/

namespace Minimmit

/-- **Quorum intersection needs no fault bound.** An L-quorum (`n − f`
    processors) and an M-quorum (`2f + 1` processors) over `Fin n` intersect
    in at least `f + 1` processors — with no `5f + 1 ≤ n` (or any other)
    relation between `n` and `f` assumed. The inclusion–exclusion bound
    `(n − f) + (2f + 1) − n = f + 1` does not mention `n`: the fault bound
    is *not* consumed by quorum intersection. -/
theorem quorum_intersect_lower_bound {n f : Nat} {L Q : Finset (Fin n)}
    (hL : lQuorum n f ≤ L.card) (hQ : mQuorum f ≤ Q.card) :
    f + 1 ≤ (L ∩ Q).card := by
  have hunion : (L ∪ Q).card ≤ n := by
    simpa using Finset.card_le_univ (L ∪ Q)
  have hQn : Q.card ≤ n := by
    simpa using Finset.card_le_univ Q
  have hcards : (L ∪ Q).card + (L ∩ Q).card = L.card + Q.card :=
    Finset.card_union_add_card_inter L Q
  simp only [lQuorum, mQuorum] at hL hQ
  omega

/-- The exact statement of `quorum_intersect_correct`, proved *without* the
    `5*f + 1 ≤ n` hypothesis: an L-quorum and an M-quorum always share a
    non-Byzantine processor, at every `n`. Hence no tightness theorem can be
    stated against quorum intersection — the property never fails, and the
    necessity of `5f + 1` must be located elsewhere (see
    `liveness_counting_fails`). -/
theorem quorum_intersect_correct_unconditional {n f : Nat}
    {L Q byz : Finset (Fin n)}
    (hL : lQuorum n f ≤ L.card) (hQ : mQuorum f ≤ Q.card)
    (hbyz : byz.card ≤ f) :
    ∃ p, p ∈ L ∧ p ∈ Q ∧ p ∉ byz := by
  by_contra h
  push Not at h
  have hsub : L ∩ Q ⊆ byz := fun p hp =>
    h p (Finset.mem_inter.mp hp).1 (Finset.mem_inter.mp hp).2
  have hinter : (L ∩ Q).card ≤ f := le_trans (Finset.card_le_card hsub) hbyz
  have hlow := quorum_intersect_lower_bound hL hQ
  omega

/-- **Sufficiency at the binding step.** Under `5f + 1 ≤ n`, the `n − 3f`
    correct processors left over in the Lemma 5.9 counting argument — the
    correct set minus at most `2f` voters for the block `b` — do reach the
    `mQuorum f = 2f + 1` threshold. This is the inequality `lemma_5_9_core`
    consumes with equality at `n = 5f + 1` (its `hWcard` step). -/
theorem liveness_counting_holds {n f : Nat} (hnf : 5 * f + 1 ≤ n) :
    mQuorum f ≤ n - 3 * f := by
  simp only [mQuorum]
  omega

/-- **Necessity, arithmetic form.** At `n = 5f` the Lemma 5.9 count fails:
    the `n − 3f = 2f` leftover correct processors are one short of the
    `mQuorum f = 2f + 1` nullify threshold. Together with
    `liveness_counting_holds` this pins `mQuorum f ≤ n - 3*f` to exactly
    `n ≥ 5f + 1`. (The inequality holds for every `f`, including the
    degenerate `f = 0`, where `n = 0` supports no quorum at all; the
    intended regime is `f ≥ 1`.) -/
theorem liveness_counting_fails (f : Nat) :
    5 * f - 3 * f < mQuorum f := by
  simp only [mQuorum]
  omega

/-- **Necessity, `Finset`-witness form.** At `n = 5f` the Lemma 5.9 counting
    structure admits a concrete bad configuration over `Fin (5 * f)`: a
    Byzantine set `byz` of size `f` (processors `0, …, f − 1`) and a set
    `V ⊆ C := univ \ byz` of correct voters for the block `b` (processors
    `f, …, 3f − 1`, size `2f`) such that

    * `C` meets the L-quorum bound `lQuorum (5f) f ≤ |C|` used for the
      correct set in `lemma_5_9_core` (`hCcard`), yet
    * `|V| < mQuorum f` — the voters for `b` cannot assemble an
      M-notarisation (the proof's first branch cannot fire), and
    * `|C \ V| < mQuorum f` — the remaining correct processors cannot supply
      the `2f + 1` qualifying messages of lines 24–28 either (the proof's
      second branch, `hWcard`, cannot fire).

    The split is the adversary's optimum: with `|C| = 4f`, any `V` with
    `|V| < 2f` leaves `|C \ V| > 2f ≥ mQuorum f` and the second branch
    fires, so exactly the balanced split `|V| = 2f` defeats both branches —
    and it exists precisely because `n = 5f` makes `|C| = 4f = 2 · 2f`.
    (For `f ≥ 1` this is a genuine configuration; at `f = 0` all sets are
    empty and the bounds hold vacuously.) -/
theorem lemma_5_9_counting_tight (f : Nat) :
    ∃ byz V : Finset (Fin (5 * f)),
      byz.card ≤ f ∧
      V ⊆ Finset.univ \ byz ∧
      lQuorum (5 * f) f ≤ (Finset.univ \ byz).card ∧
      V.card < mQuorum f ∧
      ((Finset.univ \ byz) \ V).card < mQuorum f := by
  classical
  -- byz = {0, …, f − 1}, V = {f, …, 3f − 1}
  have hb : ∀ m ∈ Finset.range f, m < 5 * f := by
    intro m hm
    have := Finset.mem_range.mp hm
    omega
  have hv : ∀ m ∈ Finset.Ico f (3 * f), m < 5 * f := by
    intro m hm
    have := (Finset.mem_Ico.mp hm).2
    omega
  refine ⟨(Finset.range f).attachFin hb, (Finset.Ico f (3 * f)).attachFin hv,
    ?_, ?_, ?_, ?_, ?_⟩
  · -- |byz| = f
    rw [Finset.card_attachFin, Finset.card_range]
  · -- V avoids byz: its members have value ≥ f
    intro i hi
    have hiv := Finset.mem_Ico.mp ((Finset.mem_attachFin hv).mp hi)
    refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ i, fun hib => ?_⟩
    have := Finset.mem_range.mp ((Finset.mem_attachFin hb).mp hib)
    omega
  · -- |C| = 5f − f = 4f meets the L-quorum bound
    rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ,
      Fintype.card_fin, Finset.card_attachFin, Finset.card_range]
    simp only [lQuorum]
    omega
  · -- |V| = 2f < 2f + 1
    rw [Finset.card_attachFin, Nat.card_Ico]
    simp only [mQuorum]
    omega
  · -- |C \ V| = 4f − 2f = 2f < 2f + 1
    have hVsub : (Finset.Ico f (3 * f)).attachFin hv ⊆
        Finset.univ \ (Finset.range f).attachFin hb := by
      intro i hi
      have hiv := Finset.mem_Ico.mp ((Finset.mem_attachFin hv).mp hi)
      refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ i, fun hib => ?_⟩
      have := Finset.mem_range.mp ((Finset.mem_attachFin hb).mp hib)
      omega
    rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hVsub,
      Finset.card_sdiff, Finset.inter_univ, Finset.card_univ,
      Fintype.card_fin, Finset.card_attachFin, Finset.card_attachFin,
      Finset.card_range, Nat.card_Ico]
    simp only [mQuorum]
    omega

end Minimmit
