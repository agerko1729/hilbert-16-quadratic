import PorticoCarry261
open Set Filter Function
open scoped Topology ContDiff
noncomputable section
namespace Chambers.Portico
open Chambers.Affine Wheel
variable {f g:Coeff} {p q v w:Plane} {K:Set Plane} {x y t:ℝ}
variable {V:Plane→Plane} {d:Coeff} {R:ℝ} {k:Key}
namespace Lift
variable (h:Lift f d K V) (e:Guard f K)
include h e
theorem bend (p:Plane):∀ᶠx:Key×Plane in 𝓝 ((0,d),p),0<x.1.1→warp V x.1.1 x.2∈rim K→
    0<wedge (warp V x.1.1 x.2) (vel f (warp V x.1.1 x.2)-x.1.1 • guide f V x.1 x.2):=by
  have hs:=h.cp
  have ht:=h.cg
  by_cases hn:p∈rim K
  swap
  · rw [←stand (V:=V) (p:=p)] at hn
    exact ((h.cp.tendsto ((0,d),p)).eventually (e.compact_rim.isClosed.isOpen_compl.mem_nhds hn)).mono fun _ h _ hk=>(h hk).elim
  rcases e.moving hn with hw|hw
  · have hc:Continuous (fun x:Key×Plane=>wedge (warp V x.1.1 x.2) (vel f (warp V x.1.1 x.2)-x.1.1 • guide f V x.1 x.2)):=by
      have hv:Continuous (vel f):=(vel_D f).continuous
      have hz:Continuous (fun x:Key×Plane=>vel f (warp V x.1.1 x.2)-x.1.1 • guide f V x.1 x.2):=(hv.comp hs).sub (continuous_fst.fst.smul ht)
      exact (hs.fst.mul hz.snd).sub (hs.snd.mul hz.fst)
    exact ((hc.tendsto ((0,d),p)).eventually_const_lt (by simpa [Wheel.spin] using hw)).mono fun _ h _ _=>h
  have hc:Continuous (fun x:Key×Plane=>wedge (warp V x.1.1 x.2) (guide f V x.1 x.2)):=(hs.fst.mul ht.snd).sub (hs.snd.mul ht.fst)
  have he:∀ᶠx:Key×Plane in 𝓝 ((0,d),p),wedge (warp V x.1.1 x.2) (guide f V x.1 x.2)<0:=
    (hc.tendsto ((0,d),p)).eventually_lt_const (by simpa using h.knot p hn hw)
  filter_upwards [he] with x hx ha hb
  have hm:=e.nonneg hb
  have hj:=mul_neg_of_pos_of_neg ha hx
  simp only [Wheel.spin,wedge,Prod.fst_sub,Prod.snd_sub,Prod.smul_fst,Prod.smul_snd,smul_eq_mul] at *
  linarith only [hj,hm]
theorem bound (p:Plane):∀ᶠx:Key×Plane in 𝓝 ((0,d),p),0<x.1.1→warp V x.1.1 x.2∈rim K→
    Bound f K (warp V x.1.1 x.2) (fderiv ℝ (warp V x.1.1) x.2 (vel (path f x.1) x.2)):=by
  filter_upwards [h.bend e p,h.cone_wedge e p] with x hx hu ha hb
  rw [guide_eq (h.smooth.differentiable one_ne_zero _)]
  refine ⟨hx ha hb,fun w hm=>?_⟩
  have hr:=mul_pos ha (hu w hm)
  rw [(geometry e hm).2.2.1]
  simp only [wedge,Prod.fst_sub,Prod.snd_sub,Prod.smul_fst,Prod.smul_snd,smul_eq_mul] at *
  linarith only [hr]
omit e in
theorem clear (hw:closure (inner K)⊆Metric.ball (0:Plane) R) (p:Plane):∀ᶠx:Key×Plane in 𝓝 ((0,d),p),
    warp V x.1.1 x.2∈closure (inner K)→x.2∈Metric.ball 0 R:=by
  by_cases hp:p∈closure (inner K)
  · exact ((continuous_snd.tendsto ((0,d),p)).eventually (Metric.isOpen_ball.mem_nhds (hw hp))).mono fun _ h _=>h
  rw [←stand (V:=V) (p:=p)] at hp
  exact ((h.cp.tendsto ((0,d),p)).eventually (isClosed_closure.isOpen_compl.mem_nhds hp)).mono fun _ h hk=>(h hk).elim
theorem raised (hw:closure (inner K)⊆Metric.ball (0:Plane) R) (ha:(zeros f).Finite):
    ∀ᶠx in 𝓝 ((0,d):Key),0<x.1→vel (path f x) 0=0→Wall f (path f x) K (warp V x.1) R:=by
  have hm:∀ᶠx in 𝓝 ((0,d):Key),∀p∈Metric.closedBall (0:Plane) R,0<x.1→vel (path f x) 0=0→
    warp V x.1 p∈closure (inner K)→p∈Metric.ball 0 R ∧
    (warp V x.1 p∈rim K→Bound f K (warp V x.1 p) (fderiv ℝ (warp V x.1) p (vel (path f x) p))) ∧
    (p≠0→0<Wheel.spin (path f x) p):=by
    apply (isCompact_closedBall _ _).eventually_forall_of_forall_eventually
    intro p _
    filter_upwards [h.interior_spin e p,h.bound e p,h.clear hw p] with z h₁ h₂ h₃ ht hz hp
    exact ⟨h₃ hp,h₂ ht,fun hn=>h₁ ht hz hn hp⟩
  filter_upwards [hm] with x hm ht hz
  refine ⟨e,ha,?_,fun _ h=>(hm _ h.1 ht hz h.2).1,fun _ h=>(hm _ h.1 ht hz h.2).2.1,fun _ h=>(hm _ h.1 ht hz h.2).2.2⟩
  intro p _
  unfold warp;have hu:=h.smooth.differentiable one_ne_zero p;fun_prop
end Lift
end Chambers.Portico
