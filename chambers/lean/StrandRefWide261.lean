/-
Copyright (C) 2026 by Alex Gerko

Permission to use, copy, modify, and/or distribute this software for any purpose with or without fee is hereby granted.

THE SOFTWARE IS PROVIDED "AS IS" AND THE AUTHOR DISCLAIMS ALL WARRANTIES WITH REGARD TO THIS SOFTWARE INCLUDING ALL IMPLIED WARRANTIES OF MERCHANTABILITY AND FITNESS. IN NO EVENT SHALL THE AUTHOR BE LIABLE FOR ANY SPECIAL, DIRECT, INDIRECT, OR CONSEQUENTIAL DAMAGES OR ANY DAMAGES WHATSOEVER RESULTING FROM LOSS OF USE, DATA OR PROFITS, WHETHER IN AN ACTION OF CONTRACT, NEGLIGENCE OR OTHER TORTIOUS ACTION, ARISING OUT OF OR IN CONNECTION WITH THE USE OR PERFORMANCE OF THIS SOFTWARE.
-/
/- Local copy of ChamberWide.lean from the manuscript archive.
   Only imports have been renamed. -/
import FourCycles.RayVariation
import Lean

/-!
We prove the neutral return variation on 0 < q < 1/2. We use
agerko1729/hilbert-16-quadratic at commit
6d37592575d94f88fe62dfdfc4c5bff25506a7fd. The strict coefficient
conditions of that repository are unchanged. We reprove the affected
parameter, slope and pole estimates and give the physical section
transfer below. For the other intermediate steps, the local command
`checkedCopy` constructs new proof terms from the repository proofs,
substituting the wider domain and the new declarations that have
already been checked. It submits each new declaration to Lean.addDecl
for kernel checking. No existing declaration is changed.
-/

namespace ChamberWide
open FourCycles
noncomputable section

def angular (p : Params) : Prop := 0 < p.q ∧ p.q < 1/2 ∧ p.C ≠ 0 ∧ 0 < p.θ
def admissible (p : Params) : Prop := 0 < p.A ∧ angular p ∧ p.strict
def half : ℝ := 1/2

open Set Filter
open scoped Topology
namespace copy.FourCycles
theorem Params.eventually_admissible {X : Type*} [TopologicalSpace X]
    (p : X → Params) (x : X) (ha : ChamberWide.admissible (p x))
    (hq : ContinuousAt (fun y => (p y).q) x)
    (hC : ContinuousAt (fun y => (p y).C) x)
    (hA : ContinuousAt (fun y => (p y).A) x)
    (he : ContinuousAt (fun y => (p y).e) x)
    (hj : ContinuousAt (fun y => (p y).j) x) :
    ∀ᶠ y in 𝓝 x, ChamberWide.admissible (p y) := by
  rcases ha with ⟨h₁, ⟨h₂, h₃, h₄, h₅⟩, h₆, h₇, h₈, h₉⟩
  have hk : 0 < (p x).k := by dsimp [Params.k]; linarith
  have hk' : ContinuousAt (fun y => (p y).k) x := continuousAt_const.sub hq
  have hβ : 0 < (p x).β := h₅.trans h₇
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
  filter_upwards [continuousAt_const.eventually_lt hA h₁, continuousAt_const.eventually_lt hq h₂,
    hq.eventually_lt continuousAt_const h₃, hC.eventually_ne h₄,
    continuousAt_const.eventually_lt ht h₅, continuousAt_const.eventually_lt ha' h₆,
    ht.eventually_lt hb' h₇, hs.eventually_lt hp' h₈, hf.eventually_lt (ht.div hb' hβ.ne') h₉]
    with y a b c d e f g i j
  exact ⟨a, ⟨b, c, d, e⟩, f, g, i, j⟩
namespace Variation
open _root_.FourCycles.Variation
theorem kernel_neg (p : Params) (h : ChamberWide.admissible p) {y : ℝ} (hy : 0 < y) (ha : y ≠ p.A) :
    kernel p y < 0 := by
  have hq : 0 < p.q := h.2.1.1
  have hk : 0 < 1 - 2*p.q := by linarith [h.2.1.2.1]
  have hp := h.1
  apply div_neg_of_neg_of_pos _ (sq_pos_of_ne_zero (sub_ne_zero.mpr ha))
  exact mul_neg_of_neg_of_pos (neg_neg_of_pos (Real.rpow_pos_of_pos hy _)) (by positivity)

namespace Exterior
open _root_.FourCycles.Saddle _root_.FourCycles.Variation.Exterior
variable {p : Params}
theorem saddleRange (hp : ChamberWide.admissible p) : p.saddleRange :=
  p.saddleRange_of_positive hp.1 hp.2.1.1 (by linarith [hp.2.1.2.1])

theorem decreasing (hp : ChamberWide.admissible p) : StrictAntiOn (residual p) (Ioi p.A) := by
  have hq := hp.2.1.1
  have hθ := hp.2.1.2.2.2
  have hr := saddleRange hp
  have hder (y : ℝ) (hy : p.A < y) :
      HasDerivAt (residual p) (slope p y * heightD p y - heightD p y/4) y :=
    (W_deriv_all p hr (by linarith) (hp.1.trans hy) hy.ne').sub
      ((height_derivative p hr (hp.1.trans hy)).div_const 4)
  apply strictAntiOn_of_deriv_neg (convex_Ioi _) (fun t ht => (hder _ ht).continuousAt.continuousWithinAt)
  rw [interior_Ioi]
  intro y hy
  rw [(hder _ hy).deriv]
  have h := slope_bound hp.1 hq (by linarith [hp.2.1.2.1]) hθ (hθ.trans hp.2.2.2.1)
    hp.2.2.1.le hp.2.2.2.2.2.le hy
  have ht := heightD_right p (hp.1.trans hy) hy
  have hq' := p.gamma_lt_quarter hr.2.2.2
  linarith only [mul_lt_mul_of_pos_right (h.trans hq') ht]

end Exterior
end Variation
end copy.FourCycles


end

open Lean
private def newName (n : Name) : Name := `ChamberWide.copy ++ n

private def rewriteDomain (x : Expr) (env : Environment) : Expr :=
  x.replace fun y => do
    if y.isAppOfArity `LT.lt 4 && y.appFn!.appArg!.isAppOf `FourCycles.Params.q then
      let b := y.appArg!
      if b.isAppOf `HDiv.hDiv && b.appArg!.isAppOf `OfNat.ofNat &&
          b.appArg!.appFn!.appArg! == .lit (.natVal 3) &&
          b.appFn!.appArg!.isAppOf `OfNat.ofNat &&
          b.appFn!.appArg!.appFn!.appArg! == .lit (.natVal 1) then
        return mkApp y.appFn! (.const `ChamberWide.half [])
    match y with
    | .const n lvls =>
      if n == `FourCycles.Params.admissible then return .const `ChamberWide.admissible lvls
      if n == `FourCycles.Params.angular then return .const `ChamberWide.angular lvls
      if env.contains (newName n) then return .const (newName n) lvls
      none
    | _ => none

private partial def checkedCopy (n : Name) : CoreM Unit := do
  let env ← getEnv
  if env.contains (newName n) then return ()
  let some d := env.find? n | throwError "missing declaration {n}"
  let consts := d.type.getUsedConstants
  unless consts.contains `FourCycles.Params.admissible || consts.contains `FourCycles.Params.angular do return ()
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
run_cmd Lean.Elab.Command.liftCoreM (checkedCopy `FourCycles.Variation.Regular.ratio_derivative)
set_option maxHeartbeats 3000000 in
run_cmd Lean.Elab.Command.liftCoreM (checkedCopy `FourCycles.Variation.Regular.neutral)
set_option maxHeartbeats 3000000 in
run_cmd Lean.Elab.Command.liftCoreM (checkedCopy `FourCycles.Variation.Germ.Window.Crossing.orientation)

noncomputable section
open Set Filter FourCycles.Variation FourCycles.Restoration
open scoped Topology
variable {p : Params} {D : Family} {x : ℝ}
variable {v : Germ p D x} {L : Loop p.field} {w : Germ.Window v L}

private theorem passage (hoff : v.start.2 ≠ p.A) (hp : admissible p) (hT : L.T = v.T) (he : L.z 0 = v.start) :
    (∀ t, 0 < (L.z t).2) ∧ ∃ s ∈ Ioo 0 v.T, (L.z s).2 = p.A ∧ 0 < (p.field.eval (L.z s)).2 := by
  obtain ⟨d⟩ := Saddle.arcs_of_positive (ChamberWide.copy.FourCycles.Variation.Exterior.saddleRange hp) L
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
  refine ⟨by rw [c.time]; exact v.pos,c.chart,c.dtime,v.disp,?_,c.returns,ChamberWide.copy.FourCycles.Variation.Germ.Window.Crossing.orientation c hp,?_,?_,?_⟩
  · exact Eventually.of_forall (fun u => by simp [Germ.Window.Crossing.maps])
  · intro t ht
    rw [c.time] at ht
    rw [c.run ht]
    obtain ⟨d⟩ := Saddle.arcs_of_positive (ChamberWide.copy.FourCycles.Variation.Exterior.saddleRange hp) L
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
  have hh := ChamberWide.copy.FourCycles.Variation.coefficient_pos hp
  simp [hr] at hh

theorem ray_derivatives {a : Plane → Plane} (hp : admissible p) (ha : AnalyticAt ℝ a 0) (hy : 0 < (a 0).2)
    (hs : p.field.attractingFocus (a 0)) (h : Confinement.HasRay p.field (a 0) x)
    (hz : slice (ray p a) 0 x = 0) (hd : deriv (slice (ray p a) 0) x = 0) :
    0 < Db (ray p a) x ∧
      (iteratedDeriv 2 (slice (ray p a) 0) x = 0 → deriv (ratio (ray p a)) x < 0) := by
  obtain ⟨g,hg⟩ := ray_germ_at ha hy hs.1.1 h hz
  have hoff : g.start.2 ≠ p.A := by rw [hg]; simpa [launch] using off_mark hp hs.1.1
  obtain ⟨L,hT,he⟩ := g.loop
  obtain ⟨w⟩ := g.window hT he
  obtain ⟨c⟩ := crossing w hoff hp
  let u := copy.FourCycles.Variation.Germ.Window.Crossing.onSection c hp
  have t : Regular u.maps p (ray p a) (x,0) := u.regular
  exact ⟨(copy.FourCycles.Variation.Regular.neutral t hp hz hd).1,
    copy.FourCycles.Variation.Regular.ratio_derivative u.regular hp u.ascending u.horizontal hd⟩

end
end ChamberWide
