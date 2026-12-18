/-
Copyright (C) 2026 by Alex Gerko

Permission to use, copy, modify, and/or distribute this software for any purpose with or without fee is hereby granted.

THE SOFTWARE IS PROVIDED "AS IS" AND THE AUTHOR DISCLAIMS ALL WARRANTIES WITH REGARD TO THIS SOFTWARE INCLUDING ALL IMPLIED WARRANTIES OF MERCHANTABILITY AND FITNESS. IN NO EVENT SHALL THE AUTHOR BE LIABLE FOR ANY SPECIAL, DIRECT, INDIRECT, OR CONSEQUENTIAL DAMAGES OR ANY DAMAGES WHATSOEVER RESULTING FROM LOSS OF USE, DATA OR PROFITS, WHETHER IN AN ACTION OF CONTRACT, NEGLIGENCE OR OTHER TORTIOUS ACTION, ARISING OUT OF OR IN CONNECTION WITH THE USE OR PERFORMANCE OF THIS SOFTWARE.
-/
import FourCycles.RayVariation
import AscendNegative261
import Lean

/-!
Neutral variation for negative q. The two final statements use the
actual forward displacement on a horizontal ray, the normalized
direction `Params.direction` and the horizontal constant. No duration,
projection, coefficient profile, or other orbit is assumed in the
one-orbit statement.

We adapt the terms of agerko1729/hilbert-16-quadratic at
6d37592575d94f88fe62dfdfc4c5bff25506a7fd. The local procedure
`checkedCopy` sends changed declarations to Lean.addDecl for kernel
checking. The new estimates below address both the change of the
decreasing pole and the increase of the horizontal shift error on
the exterior excursion. The earlier declarations remain unaltered.
-/

namespace ChamberNegativeVariation
open FourCycles
noncomputable section

def rangeQ (q : ℝ) : Prop := -(1/2) < q ∧ q < 0
def angular (p : Params) : Prop := rangeQ p.q ∧ p.q < 1/3 ∧ p.C ≠ 0 ∧ 0 < p.θ
def strict (p : Params) : Prop := 0 < p.α ∧ 0 < p.β ∧ p.pStar < p.p ∧ (p.β+p.α)*p.f p.p < p.θ
def admissible (p : Params) : Prop := 0 < p.A ∧ angular p ∧ strict p

open Set Filter
open scoped Topology
namespace copy.FourCycles
theorem Params.eventually_admissible {X : Type*} [TopologicalSpace X]
    (p : X → Params) (x : X) (ha : ChamberNegativeVariation.admissible (p x))
    (hq : ContinuousAt (fun y => (p y).q) x)
    (hC : ContinuousAt (fun y => (p y).C) x)
    (hA : ContinuousAt (fun y => (p y).A) x)
    (he : ContinuousAt (fun y => (p y).e) x)
    (hj : ContinuousAt (fun y => (p y).j) x) :
    ∀ᶠ y in 𝓝 x, ChamberNegativeVariation.admissible (p y) := by
  rcases ha with ⟨h₁, ⟨⟨hlo,h₂⟩, h₃, h₄, h₅⟩, h₆, h₇, h₈, h₉⟩
  have hk : 0 < (p x).k := by dsimp [Params.k]; linarith
  have hk' : ContinuousAt (fun y => (p y).k) x := continuousAt_const.sub hq
  have hτ : 0 < 1+2*(p x).q := by linarith
  have ht : ContinuousAt (fun y => (p y).θ) x := by
    unfold Params.θ
    fun_prop (disch := positivity)
  have hR (z : X → ℝ) (hz : ContinuousAt z x) (hz' : z x ≠ 0) :
      ContinuousAt (fun y => (p y).R (z y)) x := by
    have hN : ContinuousAt (fun y => (p y).xNull (z y)) x := by
      unfold Params.xNull
      fun_prop (disch := positivity)
    unfold Params.R
    fun_prop
  have ha' : ContinuousAt (fun y => (p y).α) x :=
    (hR _ hA h₁.ne').neg.div (continuousAt_const.add hA) (by positivity)
  have hb' : ContinuousAt (fun y => (p y).β) x :=
    (hR (fun _ => -1) continuousAt_const (by norm_num)).div
      (continuousAt_const.add hA) (by positivity)
  have hp' : ContinuousAt (fun y => (p y).p) x :=
    hA.div (continuousAt_const.add hA) (by positivity)
  have hs : ContinuousAt (fun y => (p y).pStar) x := by unfold Params.pStar; fun_prop
  have hf : ContinuousAt (fun y => (p y).f (p y).p) x := by
    unfold Params.f
    fun_prop (disch := positivity)
  filter_upwards [continuousAt_const.eventually_lt hA h₁, continuousAt_const.eventually_lt hq hlo, hq.eventually_lt continuousAt_const h₂,
    hq.eventually_lt continuousAt_const h₃, hC.eventually_ne h₄,
    continuousAt_const.eventually_lt ht h₅, continuousAt_const.eventually_lt ha' h₆,
    continuousAt_const.eventually_lt hb' h₇, hs.eventually_lt hp' h₈, ((hb'.add ha').mul hf).eventually_lt ht h₉]
    with y a b₁ b c d e f g i j
  exact ⟨a, ⟨⟨b₁,b⟩, c, d, e⟩, f, g, i, j⟩
namespace Variation
open _root_.FourCycles.Variation
variable {p : Params}

theorem coefficient_pos (h : admissible p) : 0 < -p.R p.A / p.A :=
  div_pos ((div_pos_iff_of_pos_right (by linarith [h.1] : 0 < 1+p.A)).mp h.2.2.1) h.1

theorem Exterior.saddleRange (hp : admissible p) : p.saddleRange := by
  refine ⟨hp.1,?_,hp.2.1.1.2.ne,?_⟩
  · unfold Params.k
    linarith only [hp.2.1.1.2]
  · linarith only [hp.2.1.1.1]

theorem primitive_deriv (p : Params) (ha : 0 < p.A) (hq : rangeQ p.q) {y : ℝ} (hy : 0 < y) :
    HasDerivAt (primitive p) (1 + (1+2*p.q) / y * primitive p y) y := by
  have h0 := hq.2.ne
  have hp := div_pos hy ha
  have hh := (Real.hasDerivAt_rpow_const (p := 2*p.q) (Or.inl hp.ne')).comp y
    ((hasDerivAt_id y).div_const p.A)
  have hd := ((hasDerivAt_id y).mul (hh.sub_const 1)).div_const (2*p.q)
  convert! hd using 1
  simp only [Function.comp_apply,id_eq,primitive,Real.rpow_sub hp,Real.rpow_one]
  field_simp
  ring

theorem primitive_sign (p : Params) (ha : 0 < p.A) (hq : rangeQ p.q) {y : ℝ} (hy : 0 < y)
    (hne : y ≠ p.A) : 0 < p.h y * primitive p y := by
  have hyA := div_pos hy ha
  have hqq : 2*p.q < 0 := by linarith [hq.2]
  rcases lt_or_gt_of_ne hne with h|h
  · have hl := Real.one_lt_rpow_of_pos_of_lt_one_of_neg hyA ((div_lt_one ha).mpr h) hqq
    apply mul_pos_of_neg_of_neg
    · exact div_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (sub_neg.mpr h) (by linarith)) hy
    · exact div_neg_of_pos_of_neg (mul_pos hy (sub_pos.mpr hl)) hqq
  · have hl := Real.rpow_lt_one_of_one_lt_of_neg ((one_lt_div ha).mpr h) hqq
    apply mul_pos
    · exact div_pos (mul_pos (sub_pos.mpr h) (by linarith)) hy
    · exact div_pos_of_neg_of_neg (mul_neg_of_pos_of_neg hy (sub_neg.mpr hl)) hqq

theorem Trajectory.trace_eq_general (h : Trajectory p) (ha : 0 < p.A ∧ rangeQ p.q) (t : ℝ) (ht : t ∈ Icc 0 h.T) :
    p.field.trace (h.z t) = (1+2*p.q) * h.Q t / h.y t + p.h (h.y t) := by
  have hq : h.Q t = h.x t * h.y t + p.A*p.t := by
    simp only [Trajectory.Q,Params.field_eval,Trajectory.x,Trajectory.y,Params.t,div_eq_mul_inv]
  rw [hq,←p.divergence (h.x t) (y := h.y t) (h.upper t ht).ne' (by linarith [ha.2.1])]
  dsimp only [Field.trace, Params.field, Poly.dx, Poly.dy, Trajectory.x,Trajectory.y]
  ring

theorem dilated_rate_general {p : Params} (hp : 0 < p.A ∧ rangeQ p.q) {z : ℝ → Plane} {t : ℝ}
    (h : HasDerivAt z (p.field.eval (z t)) t) :
    HasDerivAt (fun s => dilated p (z s))
      (p.field.trace (z t) * dilated p (z t) - wedge (p.field.eval (z t)) (restored p (z t))
        - b₀ p * (p.field.eval (z t)).2 - κ p * (z t).2 * (1+(z t).2)) t := by
  have hd := Retention.field_rate ⟨B p,B p⟩ h
  have hu := (hasFDerivAt_fst (𝕜 := ℝ) (p := ((B p).eval (z t),(B p).eval (z t)))).comp_hasDerivAt t hd
  have h₁ : HasDerivAt (fun s => (B p).eval (z s))
      ((B p).dx (z t) * (p.field.eval (z t)).1 + (B p).dy (z t) * (p.field.eval (z t)).2) t := hu
  have h₂ := Retention.variation_rate (Y := p.field.eval (z t)-Retention.jac p.field (z t) (z t))
    p.field h (show HasDerivAt z _ t by rw [add_sub_cancel]; exact h)
  have h₃ := h₁.add (h₂.const_mul (1+p.A)⁻¹)
  have ha := determinant p hp.1.ne' (by linarith [hp.2.1]) (z t)
  convert! h₃ using 1
  rw [restored_eq p (by linarith [hp.1])]
  simp only [dilated,wedge,κ,Prod.fst_add,Prod.snd_add,Prod.fst_sub,Prod.snd_sub,
    Prod.smul_fst,Prod.smul_snd,smul_eq_mul,neg_div] at *
  linear_combination ha

end Variation
end copy.FourCycles


end

open Lean
private def newName (n : Name) : Name :=
  if n.toString.endsWith ".congr_simp" then `ChamberNegativeVariation.copy ++ n ++ `raw
  else `ChamberNegativeVariation.copy ++ n

private def rewriteDomain (x : Expr) (env : Environment) : Expr :=
  x.replace fun y => do
    if y.isAppOfArity `LT.lt 4 && y.appArg!.isAppOf `FourCycles.Params.q then
      let a := y.appFn!.appArg!
      if a.isAppOf `OfNat.ofNat && a.appFn!.appArg! == .lit (.natVal 0) then
        return mkApp (.const `ChamberNegativeVariation.rangeQ []) y.appArg!
    match y with
    | .const n lvls =>
      if n == `FourCycles.Params.admissible then return .const `ChamberNegativeVariation.admissible lvls
      if n == `FourCycles.Params.angular then return .const `ChamberNegativeVariation.angular lvls
      if n == `FourCycles.Params.strict then return .const `ChamberNegativeVariation.strict lvls
      if env.contains (newName n) then return .const (newName n) lvls
      none
    | _ => none

private partial def checkedCopy (n : Name) : CoreM Unit := do
  let env ← getEnv
  if env.contains (newName n) then return ()
  let some d := env.find? n | throwError "missing declaration {n}"
  let consts := d.type.getUsedConstants
  unless consts.contains `FourCycles.Params.admissible || consts.contains `FourCycles.Params.angular ||
        [`FourCycles.Variation.Trajectory.primitiveI_general,
        `FourCycles.Variation.Trajectory.horizontal_pos_general,
        `FourCycles.Variation.Column.integrated_general].contains n do return ()
  let some body := d.value? true | throwError "no proof for {n}"
  for k in (consts ++ body.getUsedConstants) do
    if (`FourCycles).isPrefixOf k || (`_private.FourCycles).isPrefixOf k then checkedCopy k
  let env ← getEnv
  let name := newName n
  let type := rewriteDomain d.type env
  let value := rewriteDomain body env
  match d with
  | .thmInfo w => addDecl (.thmDecl {w with name, type, value})
  | .defnInfo w => addDecl (.defnDecl {w with name, type, value})
  | _ => throwError "expected theorem or definition {n}"

set_option maxHeartbeats 3000000 in
run_cmd Lean.Elab.Command.liftCoreM (checkedCopy `FourCycles.Variation.Regular.neutral)
set_option maxHeartbeats 3000000 in
run_cmd Lean.Elab.Command.liftCoreM (checkedCopy `FourCycles.Variation.Regular.slope)
set_option maxHeartbeats 3000000 in
run_cmd Lean.Elab.Command.liftCoreM (checkedCopy `FourCycles.Variation.Regular.outward)
set_option maxHeartbeats 3000000 in
run_cmd Lean.Elab.Command.liftCoreM (checkedCopy `FourCycles.Variation.Germ.Window.Crossing.orientation)
set_option maxHeartbeats 3000000 in
run_cmd Lean.Elab.Command.liftCoreM (checkedCopy `FourCycles.Variation.Wing.values)
set_option maxHeartbeats 3000000 in
run_cmd Lean.Elab.Command.liftCoreM (checkedCopy `FourCycles.Variation.Stroke.positive)
set_option maxHeartbeats 3000000 in
run_cmd Lean.Elab.Command.liftCoreM (checkedCopy `FourCycles.Variation.Wing.Nested.stroke)
set_option maxHeartbeats 3000000 in
run_cmd Lean.Elab.Command.liftCoreM (checkedCopy `FourCycles.Variation.Stroke.improvement_rate)
set_option maxHeartbeats 3000000 in
run_cmd Lean.Elab.Command.liftCoreM (checkedCopy `FourCycles.Variation.Passages.moment)
set_option maxHeartbeats 3000000 in
run_cmd Lean.Elab.Command.liftCoreM (checkedCopy `FourCycles.Variation.Passages.neutral)
set_option maxHeartbeats 3000000 in
run_cmd Lean.Elab.Command.liftCoreM (checkedCopy `FourCycles.Variation.Passages.nested)
set_option maxHeartbeats 3000000 in
run_cmd Lean.Elab.Command.liftCoreM (checkedCopy `FourCycles.Variation.Passages.constants)

end ChamberNegativeVariation

namespace ChamberNegativeVariation
open Set Filter FourCycles FourCycles.Variation
open scoped Topology
noncomputable section
namespace copy.FourCycles.Variation

variable {p : Params}

/-- Rotate the two moment coordinates so that the numerator has a
decreasing pole on both wings. The additive constant in this pole
cancels between the two wings at neutrality. -/
def pole (p : Params) (y : ℝ) := _root_.FourCycles.Variation.pole p y + 2*p.q*base p y
def kernel (p : Params) (y : ℝ) :=
  -p.A * ((1+2*p.q)*y-2*p.q*p.A) / scale p y / (y-p.A)^2

private theorem pressure_eq (hp : admissible p) {y : ℝ} (hy : 0 < y) (he : y ≠ p.A) :
    pole p y - p.A^(-2*p.q) = p.A * y^(-2*p.q) / (y-p.A) := by
  have hq := hp.2.1.1.2.ne
  have ha := hp.1
  unfold pole _root_.FourCycles.Variation.pole base primitive scale
  rw [Real.div_rpow hy.le ha.le, Real.rpow_add hy, Real.rpow_sub hy,Real.rpow_one,
    show -2*p.q = -(2*p.q) by ring, Real.rpow_neg hy.le,Real.rpow_neg ha.le]
  field_simp
  ring

private theorem pressure_rate (hp : admissible p) {y : ℝ} (hy : 0 < y) (ha : y ≠ p.A) :
    HasDerivAt (pole p) (kernel p y) y := by
  convert! (pole_deriv p hy ha).add ((base_rate hp hy).const_mul (2*p.q)) using 1
  unfold kernel _root_.FourCycles.Variation.kernel scale
  rw [Real.rpow_add hy,Real.rpow_one,show -2*p.q = -(2*p.q) by ring, Real.rpow_neg hy.le]
  field_simp
  ring

theorem kernel_neg (p : Params) (hp : admissible p) {y : ℝ} (hy : 0 < y) (ha : y ≠ p.A) :
    kernel p y < 0 := by
  have hq := hp.2.1.1.2
  have he : 0 < 1+2*p.q := by linarith only [hp.2.1.1.1]
  have hA := hp.1
  have hm : 0 < (1+2*p.q)*y-2*p.q*p.A := by
    linarith only [mul_pos he hy,mul_neg_of_neg_of_pos hq hA]
  exact div_neg_of_neg_of_pos (div_neg_of_neg_of_pos
    (mul_neg_of_neg_of_pos (neg_neg_of_pos hA) hm) (Real.rpow_pos_of_pos hy _))
    (sq_pos_of_ne_zero (sub_ne_zero.mpr ha))

private lemma gain {f g : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hc : ContinuousOn f (Icc a b)) (hd : ∀ t ∈ Ioo a b, HasDerivAt f (g t) t)
    (hp : ∀ t ∈ Ioo a b, 0 < g t) : f a < f b := by
  apply strictMonoOn_of_deriv_pos (convex_Icc a b) hc _ (left_mem_Icc.mpr hab.le)
    (right_mem_Icc.mpr hab.le) hab
  rw [interior_Icc]
  exact fun t ht => (hd t ht).deriv.symm ▸ hp t ht


namespace Stroke
open _root_.FourCycles.Variation.Stroke
variable {σ : ℝ} {i o : Stroke p σ} {s t : ℝ} (u : Nested i o s) {a : ℝ}

private theorem line_closed (ha : a ∈ Ioc 0 1) : MapsTo (fun t => a*t) (Icc 0 1) (Icc 0 1) :=
  fun _ ht => ⟨mul_nonneg ha.1.le ht.1,(mul_le_mul_of_nonneg_right ha.2 ht.1).trans (by simpa using ht.2)⟩

private theorem scores {y z : ℝ} (hp : admissible p) (hy : 0 < y) (hyz : y < z)
    (he : p.A ∉ Icc y z) : pole p z < pole p y ∧ base p y < base p z := by
  have pos (t : ℝ) (ht : t ∈ Icc y z) := hy.trans_le ht.1
  have ne (t : ℝ) (ht : t ∈ Icc y z) : t ≠ p.A := fun h => he (h ▸ ht)
  have dN (t : ℝ) (ht : t ∈ Icc y z) := (pressure_rate hp (pos _ ht) (ne _ ht)).neg
  have dH (t : ℝ) (ht : t ∈ Icc y z) := base_rate hp (pos _ ht)
  constructor
  · have hx := gain hyz (fun t ht => (dN t ht).continuousAt.continuousWithinAt)
      (fun t ht => dN t (Ioo_subset_Icc_self ht))
      (fun t ht => neg_pos.mpr (kernel_neg p hp (hy.trans ht.1) (ne t (Ioo_subset_Icc_self ht))))
    exact neg_lt_neg_iff.mp hx
  · exact gain hyz (fun t ht => (dH t ht).continuousAt.continuousWithinAt)
      (fun t ht => dH t (Ioo_subset_Icc_self ht))
      (fun t ht => inv_pos.mpr (Real.rpow_pos_of_pos (hy.trans ht.1) _))

include u in
theorem Nested.compressed_scores (hp : admissible p) (ha : a ∈ Ioc 0 1) (hb : o.c ≤ a*i.c) (ht : t ∈ Ioo 0 1) :
    σ*pole p (o.Y (a*t)) < σ*pole p (i.Y t) ∧ σ*base p (i.Y t) < σ*base p (o.Y (a*t)) := by
  have hd := u.height_compressed ha hb ht
  have hi := i.outside t ht
  unfold deviation at hd
  rcases i.side with e|e
  · simp only [e,one_mul,sub_pos,sub_lt_sub_iff_right] at hi hd ⊢
    exact Stroke.scores hp (i.upper t (Ioo_subset_Icc_self ht)) hd (fun h => hi.not_ge h.1)
  · simp only [e,neg_one_mul,neg_lt_neg_iff,sub_lt_sub_iff_right,neg_pos,sub_neg] at hi hd ⊢
    exact Stroke.scores hp (o.upper _ (line_closed ha (Ioo_subset_Icc_self ht))) hd (fun h => hi.not_ge h.2)

include u in
theorem Nested.scores (hp : admissible p) (ht : t ∈ Ioo 0 1) :
    σ*pole p (o.Y t) < σ*pole p (i.Y t) ∧ σ*base p (i.Y t) < σ*base p (o.Y t) := by
  simpa using Nested.compressed_scores u (a := 1) hp ⟨zero_lt_one,le_rfl⟩ (by simpa using u.duration) ht

set_option maxHeartbeats 3000000 in
run_cmd Lean.Elab.Command.liftCoreM (checkedCopy `FourCycles.Variation.Stroke.Nested.improves)

def N (w : Stroke p σ) (t : ℝ) := w.N t + 2*p.q * w.H t
def M (w : Stroke p σ) := w.numerator + 2*p.q * w.denominator

private theorem cont (w : Stroke p σ) : ContinuousOn (N w) (Icc 0 1) :=
  w.ncont.add (continuousOn_const.mul w.hcont)

private theorem rate (w : Stroke p σ) {t : ℝ} (ht : t ∈ Ioo 0 1) :
    HasDerivAt (N w) (σ*pole p (w.Y t)) t := by
  convert! (w.num t ht).add ((w.den t ht).const_mul (2*p.q)) using 1
  unfold pole
  ring

theorem M_pos (w : Stroke p σ) (hp : admissible p) : σ*p.A^(-2*p.q) < M w := by
  obtain ⟨s,hs,he⟩ := exists_hasDerivAt_eq_slope (N w) _ zero_lt_one (cont w) (fun t ht => rate w ht)
  have hz := w.outside s hs
  have hy := w.upper s (Ioo_subset_Icc_self hs)
  have ha : w.Y s ≠ p.A := by intro e; simp [e] at hz
  have hx := pressure_eq hp hy ha
  have ht := mul_pos (mul_pos hp.1 (Real.rpow_pos_of_pos hy (-2*p.q)))
    ((div_pos_iff).mpr (mul_pos_iff.mp hz))
  have hn : 0 < σ*(pole p (w.Y s)-p.A^(-2*p.q)) := by
    rw [hx, mul_comm,div_mul_eq_mul_div,mul_div_assoc]
    exact ht
  simp only [sub_zero,div_one,N] at he
  unfold M numerator denominator
  linarith only [hn,he]

include u in
theorem mon (hp : admissible p) : M o < M i ∧ i.denominator < o.denominator := by
  have hn := gain zero_lt_one ((cont i).sub (cont o))
    (fun _ ht => (rate i ht).sub (rate o ht))
    (fun _ ht => sub_pos.mpr (Nested.scores u hp ht).1)
  have hd := gain zero_lt_one (o.hcont.sub i.hcont)
    (fun t ht => (o.den t ht).sub (i.den t ht))
    (fun _ ht => sub_pos.mpr (Nested.scores u hp ht).2)
  unfold M numerator denominator
  simp only [Pi.sub_apply,N] at hn hd
  constructor <;> linarith
end Stroke

namespace Wing
variable {σ : ℝ}
def M (w : Wing p σ) := w.numerator + 2*p.q * w.denominator
theorem positive_M (w : Wing p σ) (hp : admissible p) :
    σ*p.A^(-2*p.q) < M w ∧ 0 < w.denominator := by
  unfold M
  rw [←(values w hp).1,←(values w hp).2]
  exact ⟨Stroke.M_pos (stroke w hp) hp,(Stroke.positive (stroke w hp) hp).2⟩

theorem mon {i o : Wing p σ} {s : ℝ} (u : i.Nested o s) (hp : admissible p) :
    M o < M i ∧ i.denominator < o.denominator := by
  have h := Stroke.mon (Nested.stroke u hp) hp
  unfold M
  unfold Stroke.M at h
  rwa [(values o hp).1,(values o hp).2,(values i hp).1,(values i hp).2] at h
end Wing

namespace Wings
variable {u v : Wings p}
def M (u : Wings p) (b : ℝ) := Wing.M u.e + b*Wing.M u.i
def H (u : Wings p) (b c : ℝ) := u.e.denominator + c + b*u.i.denominator

theorem positive (u : Wings p) (hp : admissible p) :
    0 < M u 1 ∧ 0 < H u u.balance 0 := by
  obtain ⟨he,he'⟩ := Wing.positive_M u.e hp
  obtain ⟨hi,hi'⟩ := Wing.positive_M u.i hp
  unfold M H
  constructor
  · linarith
  · rw [add_zero]
    exact add_pos he' (mul_pos u.balance_pos hi')

theorem shifted (u : Wings p) (hp : admissible p) :
    u.S + 2*p.q = M u u.balance / H u u.balance 0 := by
  have h := (positive u hp).2
  unfold H at h
  unfold _root_.FourCycles.Variation.Wings.S _root_.FourCycles.Variation.Wings.bound H M Wing.M
  rw [eq_div_iff h.ne',add_mul,div_mul_cancel₀ _ h.ne']
  ring

theorem compare (h : u.Nested v) (hp : admissible p) {c : ℝ}
    (hc : u.e.denominator + c < v.e.denominator)
    (hd : 0 < H u v.balance c) (hn : 0 < M u v.balance) :
    v.S + 2*p.q < M u v.balance / H u v.balance c := by
  obtain ⟨⟨s,he⟩,⟨t,hi⟩⟩ := h
  have hb := v.balance_pos
  have hm := add_lt_add (Wing.mon he hp).1 (mul_lt_mul_of_pos_left (Wing.mon hi hp).1 hb)
  have hu := add_lt_add hc (mul_lt_mul_of_pos_left (Wing.mon hi hp).2 hb)
  rw [shifted v hp]
  have ht : H u v.balance c < H v v.balance 0 := by simpa [H] using hu
  exact (div_lt_div_of_pos_right hm (hd.trans ht)).trans (div_lt_div_of_pos_left hn hd ht)

theorem decrease (h : u.Nested v) (hp : admissible p) (hu : u.balance = 1) (hv : v.balance = 1) :
    v.S < u.S := by
  obtain ⟨s,he⟩ := h.1
  have e := hv.trans hu.symm
  have hM : 0 < M u v.balance := by rw [hv]; exact (positive u hp).1
  have hH : 0 < H u v.balance 0 := by rw [e]; exact (positive u hp).2
  have ht := compare h hp (show u.e.denominator + 0 < v.e.denominator by simpa using (Wing.mon he hp).2)
    hH hM
  rw [e,←shifted u hp] at ht
  linarith only [ht]

private theorem compare_deriv {f g : ℝ → ℝ} {a b x : ℝ}
    (df : HasDerivAt f a x) (dg : HasDerivAt g b x) (he : f x = g x)
    (hv : ∀ᶠ y in 𝓝[>] x, f y ≤ g y) : a ≤ b := by
  by_contra! hn
  have ht := eventually_nhdsWithin_sign_eq_of_deriv_pos
    ((df.sub dg).deriv.symm ▸ sub_pos.mpr hn) (show (f-g) x = 0 from sub_eq_zero.mpr he)
  obtain ⟨y,hy,hm,hg⟩ := (hv.and ((ht.filter_mono nhdsWithin_le_nhds).and self_mem_nhdsWithin)).exists
  rw [sign_pos (sub_pos.mpr hg),sign_eq_one_iff] at hm
  exact (sub_pos.mp (show 0 < f y-g y from hm)).not_ge hy

theorem falling_of_le (u : Wings p) (hp : admissible p) (hbal : u.balance = 1) {S c b : ℝ → ℝ} {x z d : ℝ}
    (hS : HasDerivAt S z x) (hc : HasDerivAt c d x) (hd : d < 0) (hb : HasDerivAt b 0 x)
    (es : S x = u.S) (ec : c x = u.e.c) (eb : b x = u.balance)
    (he : ∀ᶠ y in 𝓝[>] x, ∃ v : Wings p, u.Nested v ∧ S y = v.S ∧ v.e.c ≤ c y ∧ c y ≤ c x ∧ b y = v.balance) :
    z < 0 := by
  let w := Wing.stroke u.e hp
  obtain ⟨r,hr,q,hq,h⟩ := Stroke.improvement_rate w hp
  let k := fun y => w.improvement r (c y/u.e.c)
  have hpos : 0 < u.e.c := w.pos
  have eq : c x/u.e.c = 1 := by rw [ec,div_self hpos.ne']
  have hk : HasDerivAt k (q*(d/u.e.c)) x := h.comp_of_eq x (hc.div_const _) eq.symm
  have hk' : 0 < q*(d/u.e.c) := mul_pos_of_neg_of_neg hq (div_neg_of_neg_of_pos hd hpos)
  have ek : k x = 0 := by simp [k,eq,Stroke.improvement_at_one]
  let N := fun y => M u (b y)
  let H := fun y => Wings.H u (b y) (k y)
  have hn : 0 < N x := by unfold N; rw [eb,hbal]; exact (positive u hp).1
  have hh : 0 < H x := by unfold H; rw [eb,ek]; exact (positive u hp).2
  have dN : HasDerivAt N 0 x := by
    simpa only [zero_mul] using! (hb.mul_const (Wing.M u.i)).const_add (Wing.M u.e)
  have dH : HasDerivAt H (q*(d/u.e.c)) x := by
    simpa only [zero_mul,add_zero] using! (hk.const_add u.e.denominator).add (hb.mul_const u.i.denominator)
  have hz := dN.div dH hh.ne'
  simp only [zero_mul,zero_sub] at hz
  have hz' : -(N x * (q*(d/u.e.c))) / H x ^ 2 < 0 :=
    div_neg_of_neg_of_pos (neg_neg_of_pos (mul_pos hn hk')) (sq_pos_of_pos hh)
  refine (compare_deriv (hS.add_const (2*p.q)) hz ?_ ?_).trans_lt hz'
  · simp only [Pi.div_apply,N,H,eb,ek,es]
    exact shifted u hp
  filter_upwards [he,(dN.continuousAt.eventually (lt_mem_nhds hn)).filter_mono nhdsWithin_le_nhds,(dH.continuousAt.eventually (lt_mem_nhds hh)).filter_mono nhdsWithin_le_nhds] with y hy hn' hy'
  obtain ⟨v,hv,hs,he,hc',he'⟩ := hy
  obtain ⟨s,ha⟩ := hv.1
  have h₁ : u.e.denominator + k y < v.e.denominator := by
    have ht : 0 < v.e.c := (Wing.stroke v.e hp).pos
    have h₁ : c y/u.e.c ∈ Ioc 0 1 :=
      ⟨div_pos (ht.trans_le he) hpos,(div_le_one hpos).mpr (ec ▸ hc')⟩
    have h₂ : v.e.c ≤ c y/u.e.c*u.e.c := by rwa [div_mul_cancel₀ _ hpos.ne']
    have hi := Stroke.Nested.improves (Wing.Nested.stroke ha hp) hp h₁ h₂ hr
    rwa [(Wing.values u.e hp).2,(Wing.values v.e hp).2] at hi
  change 0 < Wings.H u (b y) (k y) at hy'
  change 0 < M u (b y) at hn'
  change S y + 2*p.q ≤ M u (b y) / Wings.H u (b y) (k y)
  rw [he'] at hy' hn'
  rw [hs,he']
  exact (compare hv hp h₁ hy' hn').le

end Wings
namespace Passages
variable {b : ℝ} {h : Trajectory (shift p b)} {d : ℝ} {k : Trajectory (shift p d)}
variable {t s : ℝ} (u : Passages h t) (v : Passages k s)
  (hp : admissible (shift p b)) (hq : admissible (shift p d))

include u v hp hq in
theorem order (ha : admissible p) (a : Turns k s) (hf : Faster h k)
    (hh : h.w h.T = 1) (hk : k.w k.T = 1) (hw : k.w s ≤ h.w t) : k.S < h.S := by
  have he : (Passages.wings v hq).e.c ≤ (Passages.wings u hp).e.c := by
    rw [(Passages.constants u hp).2.1,(Passages.constants v hq).2.1,
      div_le_div_iff₀ (sub_pos.mpr (Passages.mid v hq).1) (sub_pos.mpr (Passages.mid u hp).1)]
    linarith
  have h₁ := Passages.neutral u hp hh
  have h₂ := Passages.neutral v hq hk
  have hi : (Passages.wings v hq).i.c ≤ (Passages.wings u hp).i.c := by rwa [h₁.2,h₂.2]
  rw [←Passages.moment u hp,←Passages.moment v hq]
  exact Wings.decrease (Passages.nested u v hp hq a hf he hi) ha h₁.1 h₂.1

end Passages

private lemma grows {f : ℝ → ℝ} {x d : ℝ} (df : HasDerivAt f d x) (hd : 0 < d) :
    ∀ᶠ y in 𝓝[>] x, f x < f y := by
  have ht := eventually_nhdsWithin_sign_eq_of_deriv_pos (f := fun y => f y-f x)
    ((df.sub_const (f x)).deriv.symm ▸ hd) (by simp)
  filter_upwards [ht.filter_mono nhdsWithin_le_nhds,self_mem_nhdsWithin] with y hy hy'
  rw [sign_pos (sub_pos.mpr (show x < y from hy')),sign_eq_one_iff] at hy
  exact sub_pos.mp hy

private lemma small {f g : ℝ → ℝ} {x K : ℝ} (df : HasDerivAt f 0 x)
    (h : ∀ᶠ y in 𝓝 x, |g y-g x| ≤ K*|f y-f x|) : HasDerivAt g 0 x := by
  rw [hasDerivAt_iff_isLittleO] at df ⊢
  simp only [smul_zero,sub_zero] at df ⊢
  apply Asymptotics.IsBigO.trans_isLittleO _ df
  apply Asymptotics.IsBigO.of_bound K
  simpa only [Real.norm_eq_abs] using h

private lemma stationary {f w : ℝ → ℝ} {x m : ℝ} (df : HasDerivAt f 0 x) (h : f x = 1)
    (hm : m < 1) :
    HasDerivAt (fun y => 1+(f y-1)/(1-min (w y) m)) 0 x := by
  refine small (K := (1-m)⁻¹) df (Eventually.of_forall ?_)
  intro y
  have hp : 0 < 1-m := sub_pos.mpr hm
  have hl : 1-m ≤ 1-min (w y) m := sub_le_sub_left (min_le_right _ _) _
  simp only [h,sub_self,zero_div,add_zero,add_sub_cancel_left,abs_div,abs_of_pos (hp.trans_le hl)]
  rw [inv_mul_eq_div]
  exact div_le_div_of_nonneg_left (abs_nonneg _) hp hl

variable {p : Params} {k : Trajectory (shift p 0)} {x t : ℝ}

theorem Passages.falling_under {z g : ℝ} (u : Passages k t)
    (hp : admissible p) (hu : k.w k.T = 1)
    {S w f W : ℝ → ℝ} (dS : HasDerivAt S z x) (dW : HasDerivAt W g x) (hg : g < 0)
    (df : HasDerivAt f 0 x) (hS : S x = k.S) (hW : W x = k.w t) (he : f x = 1)
    (compares : ∀ᶠ y in 𝓝[>] x, ∃ (b : ℝ) (h : Trajectory (shift p b)) (r : ℝ),
      admissible (shift p b) ∧ Passages h r ∧ Nonempty (Turns h r) ∧ Faster k h ∧
      S y = h.S ∧ w y = h.w r ∧ f y = h.w h.T ∧ w y ≤ W y) : z < 0 := by
  have h₀ : admissible (shift p 0) := by simpa using hp
  let a := Passages.wings u h₀
  let m := k.w t
  let c := fun y => W y/(1-W y)
  let l := fun y => 1+(f y-1)/(1-min (w y) m)
  have hm : m < 1 := (Passages.mid u h₀).1
  have hn : 0 < 1-W x := by rw [hW]; exact sub_pos.mpr hm
  have dc : HasDerivAt c (g/(1-W x)^2) x := by
    convert! dW.div (dW.const_sub 1) hn.ne' using 1
    ring
  have dg : g/(1-W x)^2 < 0 := div_neg_of_neg_of_pos hg (sq_pos_of_pos hn)
  have es : S x = a.S := hS.trans (Passages.moment u h₀).symm
  have ec : c x = a.e.c := by simp [c,hW,a,(Passages.constants u h₀).2.1]
  have el : l x = a.balance := by simp [l,he,a,(Passages.neutral u h₀ hu).1]
  have hl : HasDerivAt l 0 x := stationary df he hm
  have hd := grows ((df.const_mul m).sub dW) (by simpa using neg_pos.mpr hg)
  have hv := grows dW.neg (neg_pos.mpr hg)
  apply Wings.falling_of_le a hp (Passages.neutral u h₀ hu).1 dS dc dg hl es ec el
  filter_upwards [compares,hd,hv] with y hy hd hv
  obtain ⟨b,h,r,hb,v,⟨ht⟩,hf,hS,hw,hf',hWY⟩ := hy
  have hh : W y < m := by simpa [hW] using hv
  have hi : W y < m*f y := by
    change m*f x - W x < m*f y-W y at hd
    rw [he,hW] at hd
    dsimp only [m] at hd ⊢
    linarith
  have hn' : 0 < 1-W y := sub_pos.mpr (hh.trans hm)
  have hw' : w y < m := hWY.trans_lt hh
  obtain ⟨e,b₁,b₂⟩ := Passages.constants v hb
  rw [←hw,←hf'] at e b₂
  rw [←hw] at b₁
  have h₁ : (Passages.wings v hb).e.c ≤ c y := by
    rw [b₁]
    apply (div_le_div_iff₀ (sub_pos.mpr (hw'.trans hm)) hn').mpr
    linarith only [hWY]
  have h₂ : c y ≤ c x := by
    apply (div_le_div_iff₀ hn' hn).mpr
    rw [hW]
    dsimp only [m] at hh
    linarith only [hh]
  have h₃ : (Passages.wings v hb).i.c ≤ a.i.c := by
    have hj := (Passages.mid v hb).2
    rw [←hw,←hf'] at hj
    rw [b₂,(Passages.neutral u h₀ hu).2,←ec]
    apply (div_le_div_iff₀ (sub_pos.mpr hj) hn).mpr
    rw [hW]
    dsimp only [m] at hi
    linarith only [hi,hWY]
  have h₄ : l y = (Passages.wings v hb).balance := by
    rw [e]
    unfold l
    rw [min_eq_left hw'.le]
    field_simp [(sub_pos.mpr (hw'.trans hm)).ne']
    ring
  exact ⟨Passages.wings v hb,Passages.nested u v h₀ hb ht hf (h₁.trans (ec ▸ h₂)) h₃,
    hS.trans (Passages.moment v hb).symm,h₁,h₂,h₄⟩

end copy.FourCycles.Variation
end
end ChamberNegativeVariation

namespace ChamberNegativeVariation
open Set Filter FourCycles FourCycles.Variation FourCycles.Restoration
open scoped Topology
noncomputable section
namespace copy.FourCycles.Variation

variable {p : Params}

namespace Exterior
open _root_.FourCycles.Saddle _root_.FourCycles.Variation.Exterior

theorem A_large (hp : admissible p) : 1 < p.A := by
  have ha := hp.1
  have he := hp.2.2.2.2.1
  unfold Params.pStar Params.k at he
  have ht : 1/2 < p.p := by linarith only [he,hp.2.1.1.2]
  unfold Params.p at ht
  rw [lt_div_iff₀ (by linarith)] at ht
  linarith only [ht]

private theorem pole_bound (hp : admissible p) {y : ℝ} (hy : p.A < y) :
    -(p.k*p.A+p.q*y) < p.k*p.f p.p*(y-p.A)^2 := by
  have hA := A_large hp
  have hk : 0 < p.k := by unfold Params.k; linarith only [hp.2.1.1.2]
  have hb : 0 < 1+p.A := by linarith
  have hq := hp.2.1.1.2
  have hgt : -p.q < p.k*p.f p.p * (1+p.A) := by
    have he : p.k*p.f p.p * (1+p.A) = p.k-p.p := by
      unfold Params.f Params.p
      field_simp
      ring
    rw [he]
    have hv : p.p < 1 := (div_lt_one hb).mpr (by linarith)
    unfold Params.k
    linarith
  have hf : 0 < p.k*p.f p.p := pos_of_mul_pos_left ((neg_pos.mpr hq).trans hgt) hb.le
  have he : -(p.k*p.A+p.q*y) = -p.q*(y-p.A) - p.A := by unfold Params.k; ring
  rw [he]
  have hx : 0 < y-p.A := sub_pos.mpr hy
  rcases le_total (y-p.A) (1+p.A) with hz|hz
  · have hh := mul_lt_mul_of_pos_right (show -p.q < 1/2 by linarith only [hp.2.1.1.1]) hx
    linarith only [hh,hz,hA,mul_pos hf (sq_pos_of_pos hx)]
  · have hh := hgt.trans_le (mul_le_mul_of_nonneg_left hz hf.le)
    linarith only [mul_lt_mul_of_pos_right hh hx,hA]

theorem slope_bound (hp : admissible p) {y : ℝ} (hy : p.A < y) : slope p y < p.γ := by
  have ha := hp.1
  have hk : 1 < p.k := by unfold Params.k; linarith only [hp.2.1.1.2]
  have hk' := zero_lt_one.trans hk
  have hy' := ha.trans hy
  have hpz : p.p < z y := z_order ha hy
  have hz : z y < 1 := (div_lt_one (by linarith)).mpr (by linarith)
  have hh : p.f (z y) < p.f p.p := by
    apply div_lt_div_of_pos_right _ hk'
    exact mul_lt_mul (by linarith) (by linarith) (sub_pos.mpr (hz.trans hk)) (by linarith)
  have hs := S_pos p hy'
  have hd : 0 < Sd p y := div_pos (mul_pos hk' hs) hy'
  have he : Jd p y = Sd p y * p.f (z y) := by
    unfold Jd Sd Params.f z
    field_simp
    unfold Params.k
    ring
  have hv : poleD p y < Sd p y * p.f p.p := by
    unfold poleD Sd
    rw [div_lt_iff₀ (mul_pos hy' (sq_pos_of_pos (sub_pos.mpr hy)))]
    calc
      _ = S p y * (-(p.k*p.A+p.q*y)) := by ring
      _ < S p y * (p.k*p.f p.p*(y-p.A)^2) := mul_lt_mul_of_pos_left (pole_bound hp hy) hs
      _ = _ := by field_simp
  have hr : regularD p y < 0 := by
    rw [regularD,he]
    linarith only [mul_lt_mul_of_pos_left (mul_lt_mul_of_pos_left hh hd) hp.2.2.2.1,
      mul_lt_mul_of_pos_left hv hp.2.2.1,mul_lt_mul_of_pos_right hp.2.2.2.2.2 hd]
  exact add_lt_of_neg_right _ (div_neg_of_neg_of_pos hr (heightD_right p hy' hy))

theorem decreasing (hp : admissible p) : StrictAntiOn (residual p) (Ioi p.A) := by
  have hr := saddleRange hp
  have hder (y : ℝ) (hy : p.A < y) :
      HasDerivAt (residual p) (slope p y * heightD p y - heightD p y/4) y :=
    (W_deriv_all p hr (by linarith [hp.2.1.1.1]) (hp.1.trans hy) hy.ne').sub
      ((height_derivative p hr (hp.1.trans hy)).div_const 4)
  apply strictAntiOn_of_deriv_neg (convex_Ioi _) (fun t ht => (hder _ ht).continuousAt.continuousWithinAt)
  rw [interior_Ioi]
  intro y hy
  rw [(hder _ hy).deriv]
  have h := (slope_bound hp hy).trans (p.gamma_lt_quarter hr.2.2.2)
  have ht := heightD_right p (hp.1.trans hy) hy
  linarith only [mul_lt_mul_of_pos_right h ht]

/-- The horizontal shift in the exterior speed equation grows with
height. The extra error is linear in elapsed damping time. -/
theorem shift_bound (hp : admissible p) {y : ℝ} (hy : p.A < y) :
    0 < S p y / y ∧ S p y / y ≤ S p p.A / p.A * (1+p.h y) := by
  have ha := hp.1
  have hy' := ha.trans hy
  have he (t : ℝ) (ht : 0 < t) : S p t / t = t^(p.k-2) * t := by
    unfold S
    rw [Real.rpow_sub ht,Real.rpow_two]
    field_simp
  have hc : p.k - 2 ≤ 0 := by unfold Params.k; linarith only [hp.2.1.1.1]
  have hr := Real.rpow_le_rpow_of_nonpos ha hy.le hc
  have hd : y - p.A ≤ p.h y := by
    unfold Params.h
    rw [le_div_iff₀ hy']
    linarith only [hy]
  have hu : y ≤ p.A * (1+p.h y) := by
    linarith only [hd,mul_lt_mul_of_pos_right (A_large hp) ((sub_pos.mpr hy).trans_le hd)]
  rw [he y hy',he p.A ha]
  exact ⟨mul_pos (Real.rpow_pos_of_pos hy' _) hy', (mul_le_mul_of_nonneg_right hr hy'.le).trans
    (by rw [mul_assoc];exact mul_le_mul_of_nonneg_left hu (Real.rpow_pos_of_pos ha _).le)⟩

end Exterior

set_option maxHeartbeats 3000000 in
run_cmd Lean.Elab.Command.liftCoreM (checkedCopy `FourCycles.Variation.Passages.response_rate)
set_option maxHeartbeats 3000000 in
run_cmd Lean.Elab.Command.liftCoreM (checkedCopy `FourCycles.Variation.Passages.response_cont)
set_option maxHeartbeats 3000000 in
run_cmd Lean.Elab.Command.liftCoreM (checkedCopy `FourCycles.Variation.Passages.response_start)
set_option maxHeartbeats 3000000 in
run_cmd Lean.Elab.Command.liftCoreM (checkedCopy `FourCycles.Variation.Passages.m_cont)
set_option maxHeartbeats 3000000 in
run_cmd Lean.Elab.Command.liftCoreM (checkedCopy `FourCycles.Variation.Passages.m_start)
set_option maxHeartbeats 3000000 in
run_cmd Lean.Elab.Command.liftCoreM (checkedCopy `FourCycles.Variation.Passages.m_end)
set_option maxHeartbeats 3000000 in
run_cmd Lean.Elab.Command.liftCoreM (checkedCopy `FourCycles.Variation.Passages.m_nonneg)
set_option maxHeartbeats 3000000 in
run_cmd Lean.Elab.Command.liftCoreM (checkedCopy `FourCycles.Variation.Passages.duration_pos)

-- Give a local name to the unaltered cooperative inequality.
open Lean in
run_cmd Lean.Elab.Command.liftCoreM do
  let env ← getEnv
  let some w := env.find? `FourCycles.Variation.Passages.gain | throwError "missing gain"
  let some a := w.value? true | throwError "missing proof"
  let some n := a.getUsedConstants.find? (·.toString.endsWith ".Exterior.cooperative")
     | throwError "missing cooperative comparison"
  let some (.thmInfo d) := env.find? n | throwError "missing declaration"
  addDecl (.thmDecl { d with name := `ChamberNegativeVariation.copy.FourCycles.Variation.cooperative,
                             value := mkConst n (d.levelParams.map Level.param) })

namespace Passages
open _root_.FourCycles.Variation.Exterior
variable {b : ℝ} {h : Trajectory (shift p b)} {t : ℝ} (u : Passages h t)
variable (hp : admissible p) (hb : admissible (shift p b))

def correction (s : ℝ) := |b| * (Saddle.S p p.A / p.A) * (Passages.time u hp hb s+s)

theorem corrected_response {s : ℝ} (hs : s ∈ Ioo 0 u.duration) :
    ∃ d, Passages.response u hp hb s/2-residual p (Passages.Y u hp hb s) ≤ d ∧
      HasDerivAt (Passages.response u hp hb + Passages.correction u hp hb) d s := by
  have hd := (Passages.response_rate u hp hb hs).add
    (((Passages.time_rate u hp hb hs).add (hasDerivAt_id s)).const_mul (|b| * (Saddle.S p p.A / p.A)))
  refine ⟨_,?_,hd⟩
  let y := Passages.Y u hp hb s
  have hy : p.A < y := Passages.range_Y u hp hb hs
  obtain ⟨h₁,h₂⟩ := Exterior.shift_bound hp hy
  have hz : 0 ≤ b * (Saddle.S p y / y) + |b| * (Saddle.S p p.A / p.A)*(1+p.h y) := by
    linarith only [mul_le_mul_of_nonneg_right (neg_abs_le b) h₁.le,
      mul_le_mul_of_nonneg_left h₂ (abs_nonneg b)]
  have hv : 0 < p.h y := u.damp _ ((Passages.elapsedInv u hp hb).interior hs)
  have hh : (1+p.h y)/p.h y = (p.h y)⁻¹+1 := by field_simp
  have he := div_nonneg hz hv.le
  rw [add_div,mul_div_assoc (|b| * _),hh] at he
  change _ ≤ _ + b * (Saddle.S p y/y)/p.h y + (|b| *(Saddle.S p p.A/p.A))*((p.h y)⁻¹+1)
  linarith only [he]

variable {r : ℝ} {k : Trajectory (shift p 0)} (i : Passages k r)

/-- A quantitative duration comparison. The launch-speed gap must
exceed the uniform error from the changed force. -/
theorem gain {a : ℝ} (ha : 0 < a)
    (hgap : a+|b| *(Saddle.S p p.A/p.A)*(h.T+i.duration) < speed p (h.z 0) - speed p (k.z 0)) :
    i.duration < u.duration ∧ a*i.duration ≤ Passages.M u hp hb i.duration := by
  have h₀ : admissible (shift p 0) := by simpa using hp
  let T := min i.duration u.duration
  have ht : 0 < T := lt_min (Passages.duration_pos i h₀) (Passages.duration_pos u hb)
  have hti : T ≤ i.duration := min_le_left _ _
  have htu : T ≤ u.duration := min_le_right _ _
  have sub₁ : Icc 0 T ⊆ Icc 0 i.duration := Icc_subset_Icc_right hti
  have sub₂ : Icc 0 T ⊆ Icc 0 u.duration := Icc_subset_Icc_right htu
  have int₁ : Ioo 0 T ⊆ Ioo 0 i.duration := Ioo_subset_Ioo_right hti
  have int₂ : Ioo 0 T ⊆ Ioo 0 u.duration := Ioo_subset_Ioo_right htu
  let X := Passages.M u hp hb - Passages.M i hp h₀
  let Z := Passages.response u hp hb - Passages.response i hp h₀
  let E := Passages.correction u hp hb
  have hx : ContinuousOn X (Icc 0 T) := ((Passages.m_cont u hp hb).mono sub₂).sub ((Passages.m_cont i hp h₀).mono sub₁)
  have hz : ContinuousOn Z (Icc 0 T) :=
    ((Passages.response_cont u hp hb).mono sub₂).sub ((Passages.response_cont i hp h₀).mono sub₁)
  have he : ContinuousOn E (Icc 0 T) := continuousOn_const.mul (((Passages.elapsedInv u hp hb).cont.mono sub₂).add continuousOn_id)
  have hc : a*T ≤ X T := by
    apply cooperative ht ha hx hz he
    · intro s hs
      convert! (Passages.m_rate u hp hb (int₂ hs)).sub (Passages.m_rate i hp h₀ (int₁ hs)) using 1
      change (Passages.v u hp hb s - M u hp hb s/2) - (Passages.v i hp h₀ s - M i hp h₀ s/2) +
        (M u hp hb s - M i hp h₀ s)/2 = _
      ring
    · intro s hs hX hZ
      let y := Passages.Y u hp hb s
      let z := Passages.Y i hp h₀ s
      have hy : p.A < y := Passages.range_Y u hp hb (int₂ hs)
      have hz : p.A < z := Passages.range_Y i hp h₀ (int₁ hs)
      have hyz : z ≤ y := by
        by_contra! hlt
        exact (Saddle.height_mono p (Exterior.saddleRange hp) hy.le hz.le hlt).not_ge (sub_nonneg.mp hX)
      have hd := (Exterior.decreasing hp).antitoneOn hz hy hyz
      obtain ⟨d,hd',dh⟩ := Passages.corrected_response u hp hb (int₂ hs)
      have di := Passages.response_rate i hp h₀ (int₁ hs)
      simp only [zero_mul,zero_div,add_zero] at di
      have df := dh.sub di
      rw [show Passages.response u hp hb + Passages.correction u hp hb - Passages.response i hp h₀ = Z+E by unfold Z E; abel] at df
      refine ⟨_,?_,df⟩
      change a ≤ Passages.response u hp hb s - Passages.response i hp h₀ s at hZ
      dsimp only [y,z] at hd
      linarith
    · intro s hs
      have hh := (Passages.range_time u hp hb (sub₂ hs)).2
      have hk : 0 ≤ |b| * (Saddle.S p p.A / p.A) :=
        mul_nonneg (abs_nonneg _) (div_pos (Saddle.S_pos p hp.1) hp.1).le
      simp only [Z,E,Pi.sub_apply,response_start,correction]
      linarith [mul_le_mul_of_nonneg_left (add_le_add hh (sub₁ hs).2) hk]
    · simp [X,m_start]
    · simp [E,correction,time_start]
  have hf : i.duration < u.duration := by
    by_contra! hn
    have hm := Passages.m_nonneg i hp h₀ ⟨ht.le,hti⟩
    have hg : Passages.M u hp hb T = 0 := by rw [show T = u.duration from min_eq_right hn,m_end]
    simp only [X,Pi.sub_apply,hg] at hc
    linarith [mul_pos ha ht]
  refine ⟨hf,?_⟩
  simpa only [T,min_eq_left hf.le,X,Pi.sub_apply,m_end,sub_zero] using hc

include u hp hb in
theorem quantitative {a B : ℝ} (ha : 0 < a) (hB : 0 < B)
    (hgap : a+|b| *(Saddle.S p p.A/p.A)*(h.T+i.duration) < speed p (h.z 0) - speed p (k.z 0))
    (hbound : ∀ s ∈ Icc 0 h.T, -B ≤ speed p (h.z s)) :
    h.w t ≤ k.w r / (1+a*i.duration/B) := by
  obtain ⟨hl,hv⟩ := Passages.gain u hp hb i ha hgap
  have h₀ := Passages.duration_pos i (by simpa using hp)
  have he : Icc i.duration u.duration ⊆ Icc 0 u.duration := Icc_subset_Icc_left h₀.le
  obtain ⟨s,hs,hd⟩ := exists_hasDerivAt_eq_slope (Passages.M u hp hb) (Passages.v u hp hb) hl
    ((Passages.m_cont u hp hb).mono he) (fun t ht => Passages.m_rate u hp hb ⟨h₀.trans ht.1,ht.2⟩)
  have hy := hbound _ (Passages.range_time u hp hb (he (Ioo_subset_Icc_self hs)))
  change -B ≤ Passages.v u hp hb s at hy
  rw [hd,Passages.m_end u,le_div_iff₀ (sub_pos.mpr hl)] at hy
  have hx : a*i.duration/B ≤ u.duration-i.duration :=
    (div_le_iff₀ hB).mpr (by linarith only [hy,hv])
  have hu := h.positive _ (Ioo_subset_Icc_self u.cross)
  have hi := k.positive _ (Ioo_subset_Icc_self i.cross)
  have ee : Real.exp (u.duration-i.duration) = k.w r / h.w t := by
    rw [_root_.FourCycles.Variation.Passages.duration,_root_.FourCycles.Variation.Passages.duration,neg_sub_neg,Real.exp_sub,Real.exp_log hi,Real.exp_log hu]
  have hz : 1+a*i.duration/B ≤ k.w r / h.w t := by
    rw [←ee]
    linarith [Real.add_one_le_exp (u.duration-i.duration)]
  apply (le_div_iff₀ (by positivity)).mpr
  rw [le_div_iff₀ hu] at hz
  linarith

include i in
theorem same_order {g : Trajectory (shift p 0)} {s : ℝ}
    (j : Passages g s) (hp : admissible p) (hstart : k.x 0 < g.x 0) :
    g.w s < k.w r := by
  have hb : admissible (shift p 0) := by simpa using hp
  have ha : 0 < speed p (g.z 0) - speed p (k.z 0) := by
    rw [speed_at p _ j.starts,speed_at p _ i.starts]
    exact sub_pos.mpr (mul_lt_mul_of_pos_left (add_lt_add_left hstart _) (div_pos (Saddle.S_pos p hp.1) hp.1))
  obtain ⟨a,ha,hu⟩ := exists_between ha
  have he := (Passages.gain j hp hb i ha (by simpa using hu)).1
  exact (Real.log_lt_log_iff (g.positive _ (Ioo_subset_Icc_self j.cross))
    (k.positive _ (Ioo_subset_Icc_self i.cross))).mp (neg_lt_neg_iff.mp he)

end Passages

variable {m : Maps} {D : Family} {x t : ℝ} {β : ℝ → ℝ}
namespace Regular
variable (r : Regular m p D (point x 0)) (hz : D (point x 0) = 0)
theorem initial_gain (u : Passages (r.path hz) t) (hp : admissible p)
    (v : Branch D x β) (ht : 0 < (m.tangent (point x 0)).1) :
    ∃ a > 0, ∀ᶠ y in 𝓝[>] x, ∀ (s : Regular m p D (point y (β y))) (hy : D (point y (β y)) = 0),
      (s.path hy).y 0 = p.A →
      a*(y-x) + |β y| * (Saddle.S p p.A / p.A) * ((s.path hy).T+u.duration) <
        Exterior.speed p ((s.path hy).z 0) - Exterior.speed p ((r.path hz).z 0) := by
  let V := Saddle.S p p.A / p.A
  have hV : 0 < V := div_pos (Saddle.S_pos _ hp.1) hp.1
  let T := fun y => m.time (point y (β y))+u.duration
  let X := fun y => (m.sec (point y (β y))).1
  let d := (m.tangent (point x 0)).1
  have hsec := (r.chart.differentiableAt (by norm_num)).hasFDerivAt.comp_hasDerivAt_of_eq
    x v.velocity (by rw [v.start])
  have dX : HasDerivAt X d x := by
    have hg := (hasFDerivAt_fst (𝕜 := ℝ) (p := m.sec (point x (β x)))).comp_hasDerivAt x hsec
    exact hg
  have dT : DifferentiableAt ℝ T x :=
    ((r.dtime.differentiableAt one_ne_zero).hasFDerivAt.comp_hasDerivAt_of_eq
      x v.velocity (by rw [v.start])).differentiableAt.add_const u.duration
  have dB : HasDerivAt (fun y => |β y|) 0 x := by
    apply small (K := 1) v.deriv
    simp [v.start]
  let a := V*d/2
  have ha : 0 < a := half_pos (mul_pos hV ht)
  let f := fun y => V*X y - |β y| *V*T y - a*(y-x)
  have df : HasDerivAt f a x := by
    convert! ((dX.const_mul V).sub ((dB.mul_const V).mul dT.hasDerivAt)).sub
      (((hasDerivAt_id x).sub_const x).const_mul a) using 1
    simp only [v.start,abs_zero,zero_mul,zero_add,sub_zero,mul_one]
    unfold a
    ring
  refine ⟨a,ha,?_⟩
  filter_upwards [grows df ha] with y hy s hr he
  rw [Exterior.speed_at p _ he,Exterior.speed_at p _ u.starts,r.start_eq hz,
    show (s.path hr).z 0 = m.sec (point y (β y)) from s.start.self_of_nhds]
  change a*(y-x) + |β y| * V * T y < V*(X y+p.t) - V*(_+p.t)
  simp only [f,X,v.start,abs_zero,zero_mul,sub_self,mul_zero,sub_zero] at hy
  unfold X
  linarith only [hy]

end Regular

end copy.FourCycles.Variation
end
end ChamberNegativeVariation

namespace ChamberNegativeVariation
open FourCycles
open Set Filter FourCycles.Variation FourCycles.Restoration
open scoped Topology
namespace copy.FourCycles.Variation
variable {p : Params} {x : ℝ} {m : Maps} {D : Family} {β : ℝ → ℝ}
theorem Outward.falling {r : Regular m p D (point x 0)} {hz : D (point x 0) = 0}
    {τ : ℝ → ℝ} (u : Outward r hz β τ) (v : Branch D x β) (hp : admissible p)
    (hd : deriv (slice D 0) x = 0) (h₂ : iteratedDeriv 2 (slice D 0) x = 0) :
    deriv (fun y => m.S p (point y (β y))) x < 0 := by
  have e : Regular m p D (x,0) := r
  have dw := Regular.slope e v hp hd h₂
  have df := e.final_rate v hd h₂
  have hm := r.final_neutral hz hd
  obtain ⟨B,hB,hbound⟩ := r.speed_bound
  obtain ⟨a,ha,hgain⟩ := Regular.initial_gain r hz u.base hp v u.tangent
  let h := r.path hz
  let W := fun y => h.w (τ x) / (1 + a*(y-x)*u.base.duration/B)
  let w := fun y => m.weight p (point y (β y)) (τ y)
  have ht := Passages.duration_pos u.base (by simpa using hp)
  have hw := h.positive _ (Ioo_subset_Icc_self u.base.cross)
  have dW : HasDerivAt W (-(h.w (τ x)*(a*u.base.duration/B))) x := by
    have dh := (((((hasDerivAt_id x).sub_const x).const_mul a).mul_const u.base.duration).div_const B).const_add 1
    have hh := (hasDerivAt_const x (h.w (τ x))).div dh (by simp)
    simpa only [id_eq,sub_self,mul_zero,zero_mul,zero_div,add_zero,one_pow,mul_one,
      zero_sub,div_one] using! hh
  rw [dw.deriv]
  apply Passages.falling_under u.base (w := w) hp hm dw dW (neg_neg_of_pos (mul_pos hw (div_pos (mul_pos ha ht) hB))) df
  · rw [v.start,r.path_S hz]
  · simp [W,h]
  · rw [v.start]
    exact hm
  have hv := v.at_zero.mono_left (nhdsWithin_le_nhds (s := Ioi x))
  have hp' := ((continuous_snd.tendsto (point x 0)).comp hv).eventually (ChamberNegativeVariation.copy.FourCycles.Params.vary_eventually p hp)
  filter_upwards [hv.eventually r.eventually,v.roots.filter_mono nhdsWithin_le_nhds,hp',u.nested,
    hv.eventually hbound,hgain,self_mem_nhdsWithin] with y k he hb hk hbound hgain hxy
  obtain ⟨hs,hc,hf⟩ := hk k he
  change admissible (p.vary (0,β y)) at hb
  rw [vary_shift] at hb
  refine ⟨β y,k.path he,τ y,hb,hs,hc,hf,(k.path_S he).symm,rfl,rfl,?_⟩
  exact Passages.quantitative hs hp hb u.base (mul_pos ha (sub_pos.mpr hxy)) hB (hgain k he hs.starts) hbound

end copy.FourCycles.Variation
set_option maxHeartbeats 3000000 in
run_cmd Lean.Elab.Command.liftCoreM (checkedCopy `FourCycles.Variation.Regular.ratio_order)
set_option maxHeartbeats 3000000 in
run_cmd Lean.Elab.Command.liftCoreM (checkedCopy `FourCycles.Variation.Regular.ratio_derivative)
set_option maxHeartbeats 3000000 in
run_cmd Lean.Elab.Command.liftCoreM (checkedCopy `FourCycles.Variation.Ascending.order_at)
noncomputable section
open Set Filter FourCycles.Variation FourCycles.Restoration
open scoped Topology
variable {p : Params} {D : Family} {x : ℝ}
variable {v : Germ p D x} {L : Loop p.field} {w : Germ.Window v L}

private theorem passage (hoff : v.start.2 ≠ p.A) (hp : admissible p) (hT : L.T = v.T) (he : L.z 0 = v.start) :
    (∀ t, 0 < (L.z t).2) ∧ ∃ s ∈ Ioo 0 v.T, (L.z s).2 = p.A ∧ 0 < (p.field.eval (L.z s)).2 := by
  obtain ⟨d⟩ := Saddle.arcs_of_positive (ChamberNegativeVariation.copy.FourCycles.Variation.Exterior.saddleRange hp) L
    ⟨0,by rw [he]; exact v.upper⟩
  have hh : p.A ∈ Icc (d.y d.a) (d.y d.b) := ⟨d.middle.1.le,d.middle.2.le⟩
  obtain ⟨u,hu,h₁⟩ := intermediate_value_Icc d.ab.le d.y_cont.continuousOn hh
  have h₂ : u ∈ Ioo d.a d.b :=
    ⟨hu.1.lt_of_ne (fun eq => d.middle.1.ne ((congrArg d.y eq).trans h₁)),
      hu.2.lt_of_ne (fun eq => d.middle.2.ne' ((congrArg d.y eq.symm).trans h₁))⟩
  have hz : L.z u ∈ L.z '' Icc 0 L.T := by
    have h := L.per.image_Icc L.pos 0
    rw [zero_add] at h
    rw [h]
    exact mem_range_self _
  obtain ⟨s,hs,h₃⟩ := hz
  have h₄ : (L.z s).2 = p.A := by rw [h₃]; exact h₁
  have hn : L.z s ≠ L.z 0 := by intro e; rw [e,he] at h₄; exact hoff h₄
  have h₅ : s ∈ Ioo 0 L.T :=
    ⟨hs.1.lt_of_ne (fun e => hn (by rw [←e])),
      hs.2.lt_of_ne (fun e => hn (by rw [e]; simpa using L.per 0))⟩
  exact ⟨d.pos,s,hT ▸ h₅,h₄,by rw [h₃]; exact d.rising _ h₂⟩

private theorem crossing (w : Germ.Window v L) (hoff : v.start.2 ≠ p.A) (hp : admissible p) :
    Nonempty (Germ.Window.Crossing w) := by
  obtain ⟨_,s,hs,h₁,h₂⟩ := passage hoff hp w.period w.begins
  have ht : s ∈ Icc 0 (3*v.T) := ⟨hs.1.le,by linarith [hs.1,hs.2]⟩
  let u := point x 0
  let f := fun z : Input × ℝ => (w.flow (z.2,z.1)).2
  have hf : ContDiffAt ℝ 2 f (u,s) :=
    ((w.smooth _ ht).comp (u,s) (contDiffAt_snd.prodMk contDiffAt_fst)).snd
  have h₀ : f (u,s) = p.A := by simp only [f,u,w.agrees _ ht,h₁]
  have hd : HasDerivAt (fun t => f (u,t)) (fderiv ℝ f (u,s) (0,1)) s :=
    (hf.differentiableAt (by norm_num)).hasFDerivAt.comp_hasDerivAt s
      ((hasDerivAt_const s u).prodMk (hasDerivAt_id s))
  have hu := w.ode.self_of_nhds.2 _ (w.in_range ht)
  rw [show p.vary (point x 0).2 = p from p.vary_zero,w.agrees _ ht] at hu
  have hv := (hasFDerivAt_snd (𝕜 := ℝ) (p := w.flow (s,u))).comp_hasDerivAt s hu
  have hn : fderiv ℝ f (u,s) (0,1) ≠ 0 := (hd.unique hv).symm ▸ h₂.ne'
  have hi : (fderiv ℝ f (u,s) ∘L .inr ℝ Input ℝ).IsInvertible := by
    refine ⟨ContinuousLinearEquiv.unitsEquivAut ℝ (Units.mk0 _ hn),?_⟩
    ext
    simp
  have hr : (2 : WithTop ℕ∞) ≠ 0 := by norm_num
  refine ⟨⟨s,hs.1,hs.2,h₂,hf.implicitFunction hr hi,hf.implicitFunction_apply_self hr hi,
    hf.contDiffAt_implicitFunction hr hi,?_⟩⟩
  exact (hf.eventually_apply_implicitFunction hr hi).mono (fun _ h => h.trans h₀)

theorem copy.FourCycles.Variation.Germ.Window.Crossing.regular
    (c : Germ.Window.Crossing w) (hp : admissible p) : Regular c.maps p D (point x 0) := by
  have hc (t : ℝ) : ContDiffAt ℝ 2 (fun u : ℝ × Input => (u.1+c.τ u.2,u.2)) (t,point x 0) :=
    (contDiffAt_fst.add (c.smooth.comp (t,point x 0) contDiffAt_snd)).prodMk contDiffAt_snd
  refine ⟨by rw [c.time]; exact v.pos,c.chart,c.dtime,v.disp,?_,c.returns,ChamberNegativeVariation.copy.FourCycles.Variation.Germ.Window.Crossing.orientation c hp,?_,?_,?_⟩
  · exact Eventually.of_forall (fun u => by simp [Germ.Window.Crossing.maps])
  · intro t ht
    rw [c.time] at ht
    rw [c.run ht]
    obtain ⟨d⟩ := Saddle.arcs_of_positive (ChamberNegativeVariation.copy.FourCycles.Variation.Exterior.saddleRange hp) L
      ⟨0,by rw [w.begins]; exact v.upper⟩
    exact d.pos _
  · intro t ht
    rw [c.time] at ht
    have hh := w.smooth _ (c.add_mem ht)
    rw [←c.time_eq] at hh
    exact hh.comp (f := fun u : ℝ × Input => (u.1+c.τ u.2,u.2)) _ (hc _)
  · intro t ht
    rw [c.time] at ht
    have h₁ := (continuous_snd.tendsto (t,point x 0)).eventually w.ode
    have h₂ : t+c.τ (point x 0) ∈ Ioo (-w.δ) (3*v.T+w.δ) := by rw [c.time_eq]; exact w.in_range (c.add_mem ht)
    have h₃ := (hc t).continuousAt.fst.eventually (isOpen_Ioo.mem_nhds h₂)
    filter_upwards [h₁,h₃] with u hu hv
    exact (hu.2 _ hv).comp_add_const u.1 (c.τ u.2)

set_option maxHeartbeats 3000000 in
run_cmd Lean.Elab.Command.liftCoreM (checkedCopy `FourCycles.Variation.Germ.Window.Crossing.onSection)
private theorem off_mark {m : Plane} (hp : admissible p) (hm : p.field.eval m = 0) :
    m.2 ≠ p.A := by
  intro e
  have hh := congrArg Prod.snd hm
  rw [p.field_eval] at hh
  change m.1 * m.2 + p.A/(1+2*p.q) = 0 at hh
  have hx : m.1 = p.xNull p.A := by
    rw [p.xNull_eq,eq_div_iff hp.1.ne']
    simp only [e,Params.t,div_eq_mul_inv] at *
    linarith
  have hz : m = (p.xNull p.A,p.A) := Prod.ext hx e
  rw [hz,p.field_nullcline hp.1.ne'] at hm
  have hr : p.R p.A = 0 := congrArg Prod.fst hm
  have hh := ChamberNegativeVariation.copy.FourCycles.Variation.coefficient_pos hp
  simp [hr] at hh

set_option maxHeartbeats 3000000 in
run_cmd Lean.Elab.Command.liftCoreM (checkedCopy `FourCycles.Variation.Germ.Window.Crossing.original)
private theorem transfer (g : Germ p D x) (hoff : g.start.2 ≠ p.A) (hp : admissible p) :
    ∃ u : OnSection p D x, ∃ t ∈ Icc 0 u.path.T, u.path.z t = g.start := by
  obtain ⟨L,hT,he⟩ := g.loop
  obtain ⟨w⟩ := g.window hT he
  obtain ⟨c⟩ := crossing w hoff hp
  exact ⟨copy.FourCycles.Variation.Germ.Window.Crossing.onSection c hp,
    copy.FourCycles.Variation.Germ.Window.Crossing.original c hp⟩

variable {a : Plane → Plane}
open Confinement

private theorem coefficients (hA : 0 < p.A) (hl : -(1/2) < p.q) (hq : p.q < 0)
    (ht : 0 ≤ p.θ) (hα : 0 < p.α) (hy : 0 < (a 0).2)
    (he : p.field.eval (a 0) = 0) (h : HasRay p.field (a 0) x)
    (hz : slice (ray p a) 0 x = 0) (hd : deriv (slice (ray p a) 0) x = 0) :
    admissible p := by
  have eq : slice (ray p a) 0 = rayReturn p.field (a 0) - id := by
    funext t
    simp [Restoration.slice,ray,delta]
  rw [eq] at hz hd
  have hh := h.hit
  have hr : rayReturn p.field (a 0) x = x := sub_eq_zero.mp hz
  rw [hr] at hh
  have hmul : deriv (rayReturn p.field (a 0)) x ≤ 1 := by
    have hs := (h.regular he).1.differentiableAt.hasDerivAt.sub (hasDerivAt_id x)
    rw [hs.deriv] at hd
    linarith only [hd]
  obtain ⟨_,hθ,hβ,hp,hf,_⟩ :=
    ChamberNegative.sink_single hA hq (by linarith) (by linarith) hα ht he hy h.pos hh hmul
  have hC : p.C ≠ 0 := by
    intro e
    have hk : 0 < p.k := by unfold Params.k; linarith
    have ht' : 0 < 1+2*p.q := by linarith
    unfold Params.θ at hθ
    rw [e,zero_add] at hθ
    exact (div_neg_of_neg_of_pos (mul_neg_of_neg_of_pos hq (by linarith : 0 < 1+p.q))
      (mul_pos hk (sq_pos_of_pos ht'))).not_ge hθ.le
  exact ⟨hA,⟨⟨hl,hq⟩,by linarith,hC,hθ⟩,hα,hβ,hp,hf⟩

theorem ray_derivatives (hA : 0 < p.A) (hl : -(1/2) < p.q) (hq : p.q < 0)
    (ht : 0 ≤ p.θ) (hα : 0 < p.α) (ha : AnalyticAt ℝ a 0) (hy : 0 < (a 0).2)
    (he : p.field.eval (a 0) = 0) (h : Confinement.HasRay p.field (a 0) x)
    (hz : slice (ray p a) 0 x = 0) (hd : deriv (slice (ray p a) 0) x = 0) :
    0 < Db (ray p a) x ∧
      (iteratedDeriv 2 (slice (ray p a) 0) x = 0 → deriv (ratio (ray p a)) x < 0) := by
  have hp := coefficients hA hl hq ht hα hy he h hz hd
  obtain ⟨g,hg⟩ := ray_germ_at ha hy he h hz
  have hoff : g.start.2 ≠ p.A := by rw [hg]; simpa [launch] using off_mark hp he
  obtain ⟨u,_⟩ := transfer g hoff hp
  have t : Regular u.maps p (ray p a) (x,0) := u.regular
  exact ⟨(copy.FourCycles.Variation.Regular.neutral t hp hz hd).1,
    copy.FourCycles.Variation.Regular.ratio_derivative u.regular hp u.ascending u.horizontal hd⟩
theorem ray_order {y : ℝ} (hA : 0 < p.A) (hl : -(1/2) < p.q) (hq : p.q < 0)
    (ht : 0 ≤ p.θ) (hα : 0 < p.α) (ha : AnalyticAt ℝ a 0) (hy : 0 < (a 0).2)
    (he : p.field.eval (a 0) = 0) (h : HasRay p.field (a 0) x) (k : HasRay p.field (a 0) y)
    (hz : slice (ray p a) 0 x = 0) (hd : deriv (slice (ray p a) 0) x = 0)
    (hz' : slice (ray p a) 0 y = 0) (hd' : deriv (slice (ray p a) 0) y = 0) (hxy : x < y) :
    ratio (ray p a) y < ratio (ray p a) x := by
  have hp := coefficients hA hl hq ht hα hy he h hz hd
  obtain ⟨f,hf⟩ := ray_germ_at ha hy he h hz
  obtain ⟨g,hg⟩ := ray_germ_at ha hy he k hz'
  obtain ⟨u,s,h₁,h₂⟩ := transfer f (by rw [hf]; simpa [launch] using off_mark hp he) hp
  obtain ⟨v,t,h₃,h₄⟩ := transfer g (by rw [hg]; simpa [launch] using off_mark hp he) hp
  have h₅ : u.path.y s = v.path.y t := by simp [Trajectory.y,h₂,h₄,hf,hg,launch]
  have h₆ : u.path.x s < v.path.x t := by simpa [Trajectory.x,h₂,h₄,hf,hg,launch] using hxy
  have h₇ : 0 < u.path.Q s := by
    rw [Trajectory.Q,h₂,hf,shift_zero]
    exact launch_positive he hy h.pos
  have he := copy.FourCycles.Variation.Ascending.order_at u.ascending v.ascending hp h₁ h₃ h₅ h₇ h₆
  exact copy.FourCycles.Variation.Regular.ratio_order u.regular hp u.ascending v.ascending he hd hd'

end
end ChamberNegativeVariation
