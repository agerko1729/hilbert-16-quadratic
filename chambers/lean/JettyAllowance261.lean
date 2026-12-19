import JettyChart261
open Set Filter Function
open scoped Topology ContDiff
noncomputable section
namespace Chambers.Jetty.Dock
open FourCycles (Params)
open Sct.Jump (Site F decode)
open Sct.Jump.Fade (axis paint ink tower canvas cap start)
open ChamberWeakWall (Wall)
open Ascend.Basin (code)
open Bautin (model)
variable {f:Coeff} {p:Params} {v:Site} {z:Space} {q C A b:ℝ}
open Sct.Jump.Fade (fine cost tariff continuous_margin accrued board region compact budget inside)
open ChamberSecant (margin)
open ChamberWeakPath (bound curve)
def ocean (q C A:ℝ):=decode (tower ((q,C),A))

theorem out (h:Dock p):ocean p.q p.C p.A=p:=congrArg decode (Sct.Jump.Fade.is_tower (v:=code p) h.toWall)
theorem drift (X t:ℝ):curve (ocean q C A) X t=ocean q (C+X*t) (A+t):=by
  unfold ocean curve tower paint
  simp only [add_zero];rfl
theorem fine_cont (h:Wall (ocean q C A)):ContinuousAt (fun a=>fine (ocean q C a)) A:=by
  have ha:0<A:=h.apos
  have h₂:0<1+2*q:=h.q2
  have hm:0<margin (A/(1+A)) q:=ChamberSecant.margin_pos h.shape
  have hz:0<1-q-q*A:=ChamberWeakPath.pos h
  have ht:0< -(2/(1+A)-(1-q)):=neg_pos.mpr (ChamberWeakPath.negative h)
  have hq:q≠0:=h.nz
  have hu:0<1-A/(1+A):=sub_pos.mpr h.phi
  have hk:0<1-q:=h.kpos
  have hc:ContinuousAt (fun t:ℝ=>t/(1+t)) A:=by fun_prop (disch:=positivity)
  have hh:ContinuousAt (fun t:ℝ=>margin (t/(1+t)) q) A:=
    (continuous_margin h).comp (f:=fun t:ℝ=>t/(1+t)) (x:=A) hc
  unfold fine cost tariff ChamberResponse.yA Params.p Params.γ Params.t Params.f Params.k ocean decode tower paint
  dsimp only
  fun_prop (disch:=positivity)


theorem allowance (h:Chart ((q,C),A)) (b:ℝ):
    ∃L>0,∀ u∈Icc A b,∀ y≥C,max 0 (bound (ocean q y u))≤L*(1+y):=by
  have hd (u:ℝ) (hu:u∈Icc A b) (y:ℝ) (hy:C≤y):Chart ((q,y),u):=
    ⟨h.1,h.2.1,h.2.2.1.trans_le hy,h.2.2.2.trans_le hu.1⟩
  have hc:ContinuousOn (fun u=>fine (ocean q C u)) (Icc A b):=
    fun u hu=>(fine_cont (hd u hu C le_rfl).dock.toWall).continuousWithinAt
  obtain ⟨L,hL⟩:=(isCompact_Icc.image_of_continuousOn hc).bddAbove
  refine ⟨max 1 L,lt_of_lt_of_le zero_lt_one (le_max_left ..),fun u hu y hy=>?_⟩
  have hi:= (hd u hu y hy).dock.toWall
  have hh:=accrued hi
  change max 0 (bound (ocean q y u))≤fine (ocean q C u)*(1+y) at hh
  exact hh.trans (mul_le_mul_of_nonneg_right ((hL (mem_image_of_mem _ hu)).trans (le_max_right ..)) (add_pos one_pos hi.cp).le)
theorem at_initial (h:Dock p):ContinuousAt (fun v:Site=>initial (decode v)) (code p):=by
  have h₂:1+2*p.q≠0:=h.toWall.q2.ne'
  unfold initial Ascend.vertex Params.t code decode Ascend.base
  fun_prop (disch:=assumption)
theorem Label.limit {Y:Type*} [TopologicalSpace Y] {P:Y→Site} {y:Y} (hc:ContinuousAt P y)
    (h:Dock (decode (P y))) (hs:∃ᶠ w in 𝓝 y,Label f (decode (P w))):Label f (decode (P y)):=by
  obtain ⟨w,hw⟩:=hs.exists
  refine ⟨hw.1,?_⟩
  rw [←closure_closure]
  exact mem_closure_iff_frequently.mpr ((h.at_initial.comp (f:=P) (x:=y) hc).tendsto.frequently (hs.mono fun _ h=>h.2))
end Chambers.Jetty.Dock