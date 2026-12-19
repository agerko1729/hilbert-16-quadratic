import PorticoBanker261
open Set Filter Function
open scoped Topology ContDiff
noncomputable section
namespace Chambers.Portico
open Chambers.Affine Wheel
variable {f g:Coeff} {p q v w:Plane} {K:Set Plane} {x y t:ℝ}
namespace Local
open Hinge.Pier (Yard)
open FourCycles.Confinement (HasRay ZeroTrace Signed)
open RootsChart
open FourCycles.Confinement.Hopf (Half)
open FourCycles.Focus.General (D4 D6 D8 mode)
variable {H:Signed (field f) 0} {B:Half H} {r s:ℝ} {u:Data}
def Unit (f:Coeff) (x:ℝ):=Hit f x ∧ deriv (gap f) x=0
lemma find (h:Yard g 0) (hn:neutral g):∃x,Unit g x:=by
  by_contra! hh
  apply Capture.nonneutral_of_hyperbolic (g:=g) _ hn
  intro G hG
  have hr:Rotor g:=⟨h.1.zero,yard_dir h⟩
  have hg:=periodic_guard hr h.1.det hG (h.1.surround hG)
  obtain ⟨x,hx,he⟩:=hg.point (show (1,0)≠(0:Plane) by simp)
  have hk:FourCycles.launch 0 x∈G:=by rw [Wall.peg_eq];simpa [Portico.peg,Wheel.Wash.peg] using he.1
  have hi:Hit g x:=Hinge.fixed (Hinge.on_rim hG (h.1.surround hG) h.2.1 h.2.2) hG hx hk
  obtain ⟨Γ,hΓ,hP⟩:=hi.1.orbit h.2.1.1 (sub_eq_zero.mp hi.2)
  rw [hG.eq_of_mem hP.periodic hk (hΓ.symm.subset (mem_singleton _)).1]
  exact ⟨_,_,hP,fun hd=>hh _ ⟨hi,by rw [gap,FourCycles.Confinement.delta_eq hi.1 h.2.1.1,hd,sub_self]⟩⟩
lemma Unit.neutral (h:Unit g x) (hz:vel g 0=0):neutral g:=by
  obtain ⟨G,hG,hP⟩:=h.1.1.orbit ((field_eval ..).trans hz) (sub_eq_zero.mp h.1.2)
  have he:=h.2
  rw [gap,FourCycles.Confinement.delta_eq h.1.1 ((field_eval ..).trans hz),sub_eq_zero] at he
  exact (Return.neutral_iff_return _).mpr ⟨_,_,_,hP,he⟩
def slope (v:Coeff×ℝ):=deriv (gap v.1) v.2
lemma near_slope (h:Hit f x) (hz:vel f 0=0):ContinuousAt slope (f,x):=by
  let G:=fun v:Coeff×ℝ=>gap v.1 v.2
  have he:= (Ascend.Basin.Vale.passes ((field_eval ..).trans hz) h.1).1
  have hi:AnalyticAt ℝ G (f,x):=he.comp_of_eq ((analyticAt_fst.prod analyticAt_const).prod analyticAt_snd) rfl
  have ht:ContinuousAt (fun v=>fderiv ℝ G v (0,1)) (f,x):=hi.fderiv.continuousAt.clm_apply continuousAt_const
  apply ht.congr_of_eventuallyEq
  filter_upwards [hi.eventually_analyticAt] with v hv
  exact (hv.differentiableAt.hasFDerivAt.comp_hasDerivAt v.2 ((hasDerivAt_const _ v.1).prodMk (hasDerivAt_id' v.2))).deriv
lemma narrow (h:Yard g 0) (hc:¬circuit g) (hn:¬neutral g) (hr:0<r):
    ∀ᶠk in 𝓝 g,vel k 0=0→∀x,Unit k x→x<r:=by
  apply Filter.mem_iff_ultrafilter.mpr
  intro l hl
  change ∀ᶠk in (l:Filter Coeff),vel k 0=0→∀x,Unit k x→x<r
  by_contra! hh
  have he:∀ᶠ k in (l:Filter Coeff),∃x,Unit k x ∧ vel k 0=0 ∧ r≤x:=by
    filter_upwards [hh] with k hk
    obtain ⟨he,x,hx,hr⟩:=hk
    exact ⟨x,hx,he,hr⟩
  obtain ⟨v,hv⟩:=he.choice
  have hg:Tendsto id (l:Filter Coeff) (𝓝 g):=tendsto_id.mono_left hl
  obtain ⟨x,hx,hh⟩:=hits_limit h hc hg (hv.mono fun _ h=>⟨h.1.1,h.2.1⟩)
  have hp:=hr.trans_le (ge_of_tendsto hx (hv.mono (fun _ h=>h.2.2)))
  have hs:Hit g x:=(hh.resolve_left hp.ne').1
  have hj:deriv (gap g) x≠0:=fun hd=>hn ((show Unit g x from ⟨hs,hd⟩).neutral h.1.zero)
  obtain ⟨_,hu,hh⟩:=(hv.and ((hg.prodMk_nhds hx).eventually ((near_slope hs h.1.zero).eventually_ne hj))).exists
  exact hh hu.1.2
lemma uniform (h:Yard g 0) (hc:¬circuit g) (hn:¬neutral g) (hr:0<r):
    ∀ᶠk in 𝓝 g,Ruddy k→(∀x∈Ioo 0 r,¬Unit k x)→k∈U:=by
  have hm:Continuous (fun g:Coeff=>(g,(0:Plane))):=by fun_prop
  filter_upwards [narrow h hc hn hr,(hm.tendsto _).eventually h.near,Limit.simple_no_circuit h.1.simple h.1.inf hc] with k hh he hc ht hk
  have hr: Yard k 0:=he ht.1
  by_contra hu
  have hn:=not_not.mp (mt (regular_iff _).mpr hu)
  obtain ⟨x,hx⟩:=find hr (((hn.resolve_left (hr.1.nobad ht.2.ne)).resolve_left hr.1.inf).resolve_right hc)
  exact hk _ ⟨hx.1.1.pos,hh ht.1 _ hx⟩ hx
end Local
end Chambers.Portico
