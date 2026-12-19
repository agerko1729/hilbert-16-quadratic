import SkiesCoastSpring261
import AscendDaleAfter261
open Set Filter Function
open scoped Topology
noncomputable section
namespace Chambers.Skies.Median.Coast.Wind
open Chambers.Affine Trine Chart Wheel
open Chambers.Skies.Median.Coast.Arc (P Q σ sig_sq)
variable {w:Data} {f:Coeff} (h:Wind w f) (hw:w.Roots) {z:ℝ→Space}
def Settled (w:Data) (z:ℝ→Space):=∀u∈Limit.omega z,0<u.2 ∧ 1/w.B<(affine u).2 ∧ affine u≠w.q
include hw h
theorem extrema (hz:Trajectory f z) (hs:Settled w z) {s:ℝ} (hn:s≠0):
    ∃v∈Limit.omega z,0<s*(w.q.2-(affine v).2):=by
  let S:=Limit.omega z
  have hc:IsCompact S:=Chambers.disk_compact.of_isClosed_subset isClosed_setOfPred_clusterPt
    (fun _ hv=>Limit.in_disk hz.solution hv)
  have hS:S.Nonempty:=by
    obtain ⟨x,_,hx⟩:=Chambers.disk_compact.exists_mapClusterPt_of_frequently (l:=atTop)
      (Eventually.of_forall hz.mem).frequently
    exact ⟨x,hx⟩
  have hcont:ContinuousOn (fun v=>s*(affine v).2) S:=fun v hv=>
    (continuousAt_const.mul (Wheel.chart_cont (hs _ hv).1).snd).continuousWithinAt
  obtain ⟨v,hv,hmin⟩:=hc.exists_isMinOn hS hcont
  obtain ⟨a,ha,he,ha'⟩:=Limit.travels hz.solution hv
  have hj (t:ℝ):0<(a t).2:=(hs _ (ha' t)).1
  have hm:=hs _ (ha' 0)
  have hh:=ha.trajectory (s:=0) (fun e=>hm.2.2 (h.sole hw hm.2.1 (finite_zero (hj 0).ne' e).2))
  refine ⟨v,hv,?_⟩
  rw [←he]
  exact h.boost hw (Run.of_sphere hh hj) hm.2.1 hm.2.2 hn
    (fun t=>by change s*(affine (a 0)).2≤s*(affine (a t)).2;rw [he];exact hmin (ha' _))
theorem later (hz:Trajectory f z) (hs:Settled w z) (hp:∀t,0<(z t).2):
    ∃t,0<t ∧ w.q.1<(affine (z t)).1 ∧ (affine (z t)).2=w.q.2:=by
  let k:=σ h.dir
  let Y:=fun p=>k*(w.q.2-(affine p).2)
  obtain ⟨v,hv,h₁⟩:=h.extrema hw hz hs h.sig_ne
  obtain ⟨u,hu,h₂⟩:=h.extrema hw hz hs (neg_ne_zero.mpr h.sig_ne)
  rw [neg_mul,neg_pos] at h₂
  have hg (v:Space) (hv:v∈Limit.omega z):ContinuousAt Y v:=continuousAt_const.mul
    (continuousAt_const.sub (Wheel.chart_cont (hs _ hv).1).snd)
  obtain ⟨a,ha,hA⟩:=Limit.visit hv ((hg _ hv).eventually_const_lt h₁) 0
  obtain ⟨b,hb,hB⟩:=Limit.visit hu ((hg _ hu).eventually_lt_const h₂) a
  have hy (t:ℝ):HasDerivAt (Y ∘ z) (-((z t).2*Q (affine (z t)))) t:=by
    apply ((((Run.of_sphere hz hp).dy h t).const_sub w.q.2).const_mul k).congr_deriv
    change k*(-((z t).2*(k*Q (affine (z t)))))=_
    unfold k;linear_combination -((z t).2*Q (affine (z t)))*sig_sq h.dir
  change 0<Y (z a) at hA
  change Y (z b)<0 at hB
  by_contra! hn
  have hc:=FourCycles.Excursion.upcross hb (fun t _=>(hy t).differentiableAt) (by
    intro t ht ht'
    have he: (affine (z t)).2=w.q.2:=(sub_eq_zero.mp ((mul_eq_zero.mp ht').resolve_left h.sig_ne)).symm
    have hx:(affine (z t)).1<w.q.1:=by
      apply lt_of_le_of_ne
      · exact le_of_not_gt (fun e=>hn t (ha.trans_le ht.1) e he)
      intro hj
      apply hz.moving t
      have hd:vel f (affine (z t))=0:=by rw [Prod.ext hj he,←field_eval,h.base hw]
      unfold compact radial;rw [hom_affine (hp _).ne',hd];simp
    have hf:Q (affine (z t))<0:=by
      have he' : Q w.q=0:=by unfold Q;rw [←hw.transverse,hw.zn.2.1];rfl
      unfold Q at he' ⊢;rw [he]
      linarith only [he',mul_lt_mul_of_pos_right hx (center_level hw)]
    rw [(hy t).deriv]
    exact neg_pos.mpr (mul_neg_of_pos_of_neg (hp t) hf)) hA.le
  exact hB.not_ge hc.le
end Chambers.Skies.Median.Coast.Wind