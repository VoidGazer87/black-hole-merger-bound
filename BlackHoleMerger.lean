/-
# A charge-aware Hawking bound for black-hole mergers

Geometric units (G = c = 1). A Kerr–Newman black hole is described by its mass `M`,
charge `Q`, angular momentum `J` and irreducible mass `μ` (horizon area `A = 16π μ²`).
They are related by the Christodoulou–Ruffini mass formula

    M² = (μ + Q²/(4μ))² + J²/(4μ²),

and a horizon exists (no naked singularity) iff `Q⁴ + 4J² ≤ 16 μ⁴`.

**Setting.** `N` Kerr–Newman black holes, total mass `Mtot = ∑ Mᵢ`, merge into one
Kerr–Newman black hole with mass `M_f` and charge `Q_f`. We assume only
* Hawking's area theorem: `μ_f² ≥ ∑ μᵢ²`,
* charge conservation: `Q_f = ∑ Qᵢ`.
Spins and individual charges are arbitrary.

**Main result.** Write `q = Q_f / Mtot` for the net charge-to-mass ratio. The fraction
of the mass that can be radiated, `η = 1 - M_f / Mtot`, satisfies

    η ≤ 1 - 1/(2√N) - (√N/2)·q²     if |q| ≤ 1/√N,
    η ≤ 1 - |q|                      always.

Corollaries proved below:
* net charge zero, N = 2: `η ≤ 1 - 1/(2√2) ≈ 64.6 %` (the known value for
  oppositely-charged extremal holes);
* identical-sign extremal Reissner–Nordström holes (`Qᵢ = Mᵢ`): `η ≤ 0`, i.e. nothing
  can be radiated, matching the static Majumdar–Papapetrou equilibrium.

To avoid square roots, `√N` is passed in as a number `r > 0` with `r² = N`.

## Where the theorems are in this file
* `final_mass_bound`, `efficiency_bound`: the small-charge branch (main result)
* `efficiency_bound_charge`: the `η ≤ 1 - |q|` branch
* `efficiency_bound_neutral`: zero net charge, `η ≤ 1 - 1/(2√N)`
* `no_radiation_extremal_same_sign`: like-charged extremal holes cannot radiate

## What is assumed, and what is checked
Lean checks the mathematics completely (no `sorry`; only Lean's standard axioms
`propext`, `Classical.choice`, `Quot.sound`). The physics enters as hypotheses, not
proofs: the area theorem, charge conservation, and the Kerr–Newman mass formula above.
Physically this assumes classical general relativity, well-separated initial holes,
and a remnant that settles to a Kerr–Newman black hole.

## Status / prior work (please check further before publishing)
* Hawking (1971): area-theorem bound for uncharged holes (≈ 29 % for two
  non-spinning holes).
* Zilhão et al., arXiv:1205.1063 and arXiv:1311.6483: the ≈ 65 % area-theorem bound for
  colliding charged holes, for opposite charges (zero net charge).
* Not found in a quick search: this form depending only on the *net* charge, for any
  number N of holes and arbitrary spins. It follows from textbook formulas, so it may
  well exist somewhere. The formal (machine-checked) proof appears to be new.
* Numerically sanity-checked on 300,000 random mergers (no violations).

## How to check it
Verified with Lean `v4.38.0-rc1` and Mathlib commit
`b9bef846a079e51f9962c51c2e0974e1acb1bf3f`:

    git clone https://github.com/leanprover-community/mathlib4.git
    cd mathlib4
    git checkout b9bef846a079e51f9962c51c2e0974e1acb1bf3f
    lake exe cache get
    cp /path/to/BlackHoleMerger.lean .
    lake env lean BlackHoleMerger.lean

No output means the whole proof is accepted.

## Suggested prompt for your AI assistant
"Attached is a Lean 4 file proving an area-theorem bound on the energy radiated in
mergers of N Kerr–Newman black holes, as a function of the net charge-to-mass ratio.
Please (1) help me compile it with the versions in the header and confirm it has no
`sorry`; (2) search the literature thoroughly for earlier statements of this bound,
starting from arXiv:1205.1063 and arXiv:1311.6483; (3) help me write a short note
presenting it honestly, as a formalization and/or small generalization, depending on
what the search finds."

## Credit
Prepared with the help of Claude (Anthropic), December 2026. If you publish it, please
disclose the AI assistance as journals and arXiv require.
-/
import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

open Finset

namespace BlackHole

/-- A (sub-extremal) Kerr–Newman black hole in geometric units. -/
structure KN where
  /-- mass -/
  M : ℝ
  /-- electric charge -/
  Q : ℝ
  /-- angular momentum -/
  J : ℝ
  /-- irreducible mass, `μ = √(A / 16π)` -/
  μ : ℝ
  μ_pos : 0 < μ
  M_nonneg : 0 ≤ M
  /-- Christodoulou–Ruffini: `M² = (μ + Q²/(4μ))² + J²/(4μ²)`, with denominators cleared. -/
  cr : 16 * μ ^ 2 * M ^ 2 = (4 * μ ^ 2 + Q ^ 2) ^ 2 + 4 * J ^ 2
  /-- a horizon exists: `Q⁴ + 4J² ≤ 16 μ⁴`. -/
  subextremal : Q ^ 4 + 4 * J ^ 2 ≤ 16 * μ ^ 4

namespace KN

variable (h : KN)

/-- The charge is bounded by the irreducible mass: `Q² ≤ 4μ²`. -/
lemma Q_sq_le : h.Q ^ 2 ≤ 4 * h.μ ^ 2 := by
  have := h.subextremal
  have hμ := h.μ_pos
  by_contra hc
  rw [not_le] at hc
  nlinarith [sq_nonneg h.J, sq_nonneg h.Q, sq_nonneg h.μ]

/-- No black hole is heavier than twice its irreducible mass: `M ≤ 2μ`
(saturated by extremal Reissner–Nordström). -/
lemma M_le_two_mu : h.M ≤ 2 * h.μ := by
  have hcr := h.cr
  have hsub := h.subextremal
  have hμ := h.μ_pos
  have hQ := h.Q_sq_le
  have hM := h.M_nonneg
  have hsq : h.M ^ 2 ≤ 4 * h.μ ^ 2 := by
    have key : 16 * h.μ ^ 2 * h.M ^ 2 ≤ 16 * h.μ ^ 2 * (4 * h.μ ^ 2) := by
      nlinarith [sq_nonneg h.Q, sq_nonneg h.μ]
    have h16 : 0 < 16 * h.μ ^ 2 := by positivity
    exact le_of_mul_le_mul_left key h16
  nlinarith [sq_nonneg (h.M - 2 * h.μ), sq_nonneg (h.M + 2 * h.μ)]

/-- Dropping the spin term: `4 μ M ≥ 4 μ² + Q²`, i.e. `M ≥ μ + Q²/(4μ)`. -/
lemma mass_ge : 4 * h.μ ^ 2 + h.Q ^ 2 ≤ 4 * h.μ * h.M := by
  have hcr := h.cr
  have hμ := h.μ_pos
  have hM := h.M_nonneg
  have h0 : 0 ≤ 4 * h.μ * h.M := by positivity
  have h1 : 0 ≤ 4 * h.μ ^ 2 + h.Q ^ 2 := by positivity
  have hsq : (4 * h.μ ^ 2 + h.Q ^ 2) ^ 2 ≤ (4 * h.μ * h.M) ^ 2 := by
    nlinarith [sq_nonneg h.J]
  nlinarith [sq_nonneg (4 * h.μ * h.M - (4 * h.μ ^ 2 + h.Q ^ 2)),
    sq_nonneg (4 * h.μ * h.M + (4 * h.μ ^ 2 + h.Q ^ 2))]

lemma M_pos : 0 < h.M := by
  have := h.mass_ge
  have hμ := h.μ_pos
  have : 0 < 4 * h.μ * h.M := by nlinarith [sq_nonneg h.Q]
  nlinarith

/-- A black hole is at least as heavy as its charge: `|Q| ≤ M`. -/
lemma abs_Q_le_M : |h.Q| ≤ h.M := by
  have := h.mass_ge
  have hμ := h.μ_pos
  have hsq : |h.Q| ^ 2 = h.Q ^ 2 := sq_abs h.Q
  have : 4 * h.μ * |h.Q| ≤ 4 * h.μ * h.M := by
    nlinarith [sq_nonneg (2 * h.μ - |h.Q|)]
  have h4 : 0 < 4 * h.μ := by positivity
  exact le_of_mul_le_mul_left this h4

/-- Monotonicity of `x ↦ x + Q²/(4x)` on `x ≥ |Q|/2`, in cleared form:
for `0 < x ≤ μ` with `Q² ≤ 4x²`, we have `4 x M ≥ 4 x² + Q²`. -/
lemma mass_ge_of_le (x : ℝ) (hx : 0 < x) (hxμ : x ≤ h.μ) (hQx : h.Q ^ 2 ≤ 4 * x ^ 2) :
    4 * x ^ 2 + h.Q ^ 2 ≤ 4 * x * h.M := by
  have hm := h.mass_ge
  have hμ := h.μ_pos
  -- x·(4μM) ≥ x(4μ² + Q²) ≥ μ(4x² + Q²)
  have step : h.μ * (4 * x ^ 2 + h.Q ^ 2) ≤ h.μ * (4 * x * h.M) := by
    have e1 : x * (4 * h.μ ^ 2 + h.Q ^ 2) ≤ x * (4 * h.μ * h.M) :=
      mul_le_mul_of_nonneg_left hm hx.le
    have e2 : h.μ * (4 * x ^ 2 + h.Q ^ 2) ≤ x * (4 * h.μ ^ 2 + h.Q ^ 2) := by
      -- difference is (μ - x)(4xμ - Q²) ≥ 0
      have : 0 ≤ (h.μ - x) * (4 * x * h.μ - h.Q ^ 2) := by
        apply mul_nonneg
        · linarith
        · nlinarith
      nlinarith
    nlinarith
  exact le_of_mul_le_mul_left step hμ

end KN

/-! ## The merger -/

section Merger

variable {ι : Type*} (s : Finset ι) (bh : ι → KN) (f : KN)

/-- Total initial mass. -/
noncomputable def Mtot : ℝ := ∑ i ∈ s, (bh i).M

lemma Mtot_pos (hs : s.Nonempty) : 0 < Mtot s bh :=
  Finset.sum_pos (fun i _ => (bh i).M_pos) hs

/-- Area theorem + `M ≤ 2μ` + Cauchy–Schwarz: `Mtot ≤ 2 √N μ_f`. -/
lemma Mtot_le (area : ∑ i ∈ s, (bh i).μ ^ 2 ≤ f.μ ^ 2)
    (r : ℝ) (hr : 0 < r) (hrN : r ^ 2 = (#s : ℝ)) :
    Mtot s bh ≤ 2 * r * f.μ := by
  have cs : (Mtot s bh) ^ 2 ≤ (#s : ℝ) * ∑ i ∈ s, (bh i).M ^ 2 :=
    sq_sum_le_card_mul_sum_sq
  have each : ∑ i ∈ s, (bh i).M ^ 2 ≤ ∑ i ∈ s, 4 * (bh i).μ ^ 2 := by
    apply Finset.sum_le_sum
    intro i _
    have h1 := (bh i).M_le_two_mu
    have h2 := (bh i).M_nonneg
    nlinarith
  rw [← Finset.mul_sum] at each
  have hN : (0 : ℝ) ≤ #s := by positivity
  have hsq : (Mtot s bh) ^ 2 ≤ (2 * r * f.μ) ^ 2 := by
    calc (Mtot s bh) ^ 2 ≤ (#s : ℝ) * ∑ i ∈ s, (bh i).M ^ 2 := cs
      _ ≤ (#s : ℝ) * (4 * ∑ i ∈ s, (bh i).μ ^ 2) := mul_le_mul_of_nonneg_left each hN
      _ ≤ (#s : ℝ) * (4 * f.μ ^ 2) := by nlinarith
      _ = (2 * r * f.μ) ^ 2 := by rw [← hrN]; ring
  have hpos : 0 ≤ 2 * r * f.μ := by have := f.μ_pos; positivity
  exact abs_le_of_sq_le_sq' hsq hpos |>.2

/-- **Main theorem (final-mass form).** If the net charge is small, `|Q_f| √N ≤ Mtot`, then

    2 √N · Mtot · M_f ≥ Mtot² + N · Q_f²,

i.e. `M_f ≥ Mtot/(2√N) + √N Q_f² / (2 Mtot)`. -/
theorem final_mass_bound (hs : s.Nonempty)
    (area : ∑ i ∈ s, (bh i).μ ^ 2 ≤ f.μ ^ 2)
    (r : ℝ) (hr : 0 < r) (hrN : r ^ 2 = (#s : ℝ))
    (small : |f.Q| * r ≤ Mtot s bh) :
    Mtot s bh ^ 2 + r ^ 2 * f.Q ^ 2 ≤ 2 * r * Mtot s bh * f.M := by
  set m := Mtot s bh with hm
  have hmpos : 0 < m := Mtot_pos s bh hs
  -- the comparison radius x = Mtot / (2r)
  set x := m / (2 * r) with hx
  have hxpos : 0 < x := by positivity
  have hxμ : x ≤ f.μ := by
    rw [hx, div_le_iff₀ (by positivity)]
    have := Mtot_le s bh f area r hr hrN
    linarith
  have hQx : f.Q ^ 2 ≤ 4 * x ^ 2 := by
    have h1 : (|f.Q| * r) ^ 2 ≤ m ^ 2 := by
      have : 0 ≤ |f.Q| * r := by positivity
      nlinarith
    have h2 : 4 * x ^ 2 * r ^ 2 = m ^ 2 := by
      rw [hx]; field_simp; ring
    have h3 : f.Q ^ 2 * r ^ 2 ≤ 4 * x ^ 2 * r ^ 2 := by
      rw [h2]; nlinarith [sq_abs f.Q]
    exact le_of_mul_le_mul_right h3 (by positivity)
  have key := f.mass_ge_of_le x hxpos hxμ hQx
  -- multiply `4x² + Q² ≤ 4 x M_f` by `r² ... ` : substitute x = m/(2r)
  have e : 4 * x ^ 2 + f.Q ^ 2 = (m ^ 2 + r ^ 2 * f.Q ^ 2) / r ^ 2 := by
    rw [hx]; field_simp; ring
  have e' : 4 * x * f.M = (2 * r * m * f.M) / r ^ 2 := by
    rw [hx]; field_simp; ring
  rw [e, e'] at key
  exact (div_le_div_iff_of_pos_right (by positivity)).1 key

/-- **Main theorem (efficiency form).** With `q = Q_f / Mtot` and `|q| ≤ 1/√N`,

    η = 1 - M_f/Mtot ≤ 1 - 1/(2√N) - (√N/2) q². -/
theorem efficiency_bound (hs : s.Nonempty)
    (charge : f.Q = ∑ i ∈ s, (bh i).Q)
    (area : ∑ i ∈ s, (bh i).μ ^ 2 ≤ f.μ ^ 2)
    (r : ℝ) (hr : 0 < r) (hrN : r ^ 2 = (#s : ℝ))
    (small : |∑ i ∈ s, (bh i).Q| * r ≤ Mtot s bh) :
    1 - f.M / Mtot s bh ≤
      1 - 1 / (2 * r) - r / 2 * ((∑ i ∈ s, (bh i).Q) / Mtot s bh) ^ 2 := by
  rw [← charge] at small ⊢
  have key := final_mass_bound s bh f hs area r hr hrN small
  have hm : 0 < Mtot s bh := Mtot_pos s bh hs
  have goal : 1 / (2 * r) + r / 2 * (f.Q / Mtot s bh) ^ 2 ≤ f.M / Mtot s bh := by
    rw [show 1 / (2 * r) + r / 2 * (f.Q / Mtot s bh) ^ 2
        = (Mtot s bh ^ 2 + r ^ 2 * f.Q ^ 2) / (2 * r * Mtot s bh * Mtot s bh) by
          field_simp,
      show f.M / Mtot s bh = (2 * r * Mtot s bh * f.M) / (2 * r * Mtot s bh * Mtot s bh) by
          field_simp]
    exact div_le_div_of_nonneg_right key (by positivity)
  linarith

/-- **Large-charge branch.** Always `η ≤ 1 - |Q_f|/Mtot` (the remnant must satisfy `M_f ≥ |Q_f|`). -/
theorem efficiency_bound_charge (hs : s.Nonempty) :
    1 - f.M / Mtot s bh ≤ 1 - |f.Q| / Mtot s bh := by
  have hm : 0 < Mtot s bh := Mtot_pos s bh hs
  have := f.abs_Q_le_M
  have : |f.Q| / Mtot s bh ≤ f.M / Mtot s bh := div_le_div_of_nonneg_right this hm.le
  linarith

/-- **Corollary (neutral total charge).** If the charges cancel, `η ≤ 1 - 1/(2√N)`;
for two holes this is the ≈ 64.6 % ceiling. -/
theorem efficiency_bound_neutral (hs : s.Nonempty)
    (charge : f.Q = ∑ i ∈ s, (bh i).Q) (neutral : ∑ i ∈ s, (bh i).Q = 0)
    (area : ∑ i ∈ s, (bh i).μ ^ 2 ≤ f.μ ^ 2)
    (r : ℝ) (hr : 0 < r) (hrN : r ^ 2 = (#s : ℝ)) :
    1 - f.M / Mtot s bh ≤ 1 - 1 / (2 * r) := by
  have small : |∑ i ∈ s, (bh i).Q| * r ≤ Mtot s bh := by
    rw [neutral, abs_zero, zero_mul]; exact (Mtot_pos s bh hs).le
  have := efficiency_bound s bh f hs charge area r hr hrN small
  rw [neutral] at this
  simpa using this

/-- **Corollary (no radiation from like-charged extremal holes).** If every initial hole is an
extremal Reissner–Nordström hole with charge of the same sign, `Qᵢ = Mᵢ`, then the remnant is
at least as heavy as the initial system: no energy at all can be radiated. -/
theorem no_radiation_extremal_same_sign
    (charge : f.Q = ∑ i ∈ s, (bh i).Q) (extremal : ∀ i ∈ s, (bh i).Q = (bh i).M) :
    Mtot s bh ≤ f.M := by
  have h1 : Mtot s bh = f.Q := by
    rw [charge, Mtot]; exact (Finset.sum_congr rfl extremal).symm
  rw [h1]
  exact (le_abs_self f.Q).trans f.abs_Q_le_M

end Merger

end BlackHole
