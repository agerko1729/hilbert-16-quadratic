import ShoalOuter261

/-! Compact closure of the same-side two-orbit fields at fixed homogeneous part. -/
open Set Filter Function
open scoped Topology ContDiff
noncomputable section
namespace Chambers.Sct.Jump.Shoal
open FourCycles Confinement Wire
variable {u v:Site} {f:Coeff} {m:Plane} {a:Site→Plane} {x y z:ℝ} {c:Knot v}
variable {p:Params}
theorem Outer.deep (k : Outer a v x) (hf : Fixed v) : Sct.deep (decode v):=by
  have h:=k.frame
  obtain ⟨G,hG,hr⟩:=k.hit.ray.orbit h.zero k.hit.fix
  have he:=h.toPeak.surrounds _ hr.periodic
  have hn:=Ascend.strong_orbit hr.periodic h.zero (horiz _) h.tr_neg.ne he
  have ht:=k.down
  rw [dr_eq (h.at_hit k.hit).differentiableAt,delta_eq k.hit.ray h.zero,sub_neg] at ht
  exact ChamberInputs.indefinite_sink h.range (fun _ _ _=>hf.2)
    ⟨h.good k.hit,h.tr_neg⟩ h.height hn hr ht.le

theorem Place.deep (h : Place v) (hf : Fixed v) (hu : F v∈U) (ho : (field (F v)).cycles.encard=2) :
    Sct.deep (decode v):=by
  obtain ⟨a,ha⟩:=h.make (fun he=>no_event hu (.inr (.inr (.inr he))))
  obtain ⟨_,hk⟩:=ha.outer hu ho
  exact hk.deep hf

def room (f : Coeff) (u : Site) := {v | u.1=v.1 ∧ u.2.2.1≤v.2.2.1 ∧ Place v ∧ JoinedIn U f (F v)}
def shell (f : Coeff) (u : Site):=closure (room f u)
structure Bed (f : Coeff) (u : Site) : Prop where
  fixed : Fixed u
  entry : (room f u).Nonempty
  two : (field f).cycles.encard=2

namespace Bed
variable (h : Bed f u)
include h
theorem present : (shell f u).Nonempty:=h.entry.mono subset_closure
theorem pressure (hv : v∈room f u) : deep (decode v):=
  hv.2.2.1.deep (h.fixed.other hv.1) hv.2.2.2.target_mem ((count hv.2.2.2).symm.trans h.two)
theorem compact : IsCompact (shell f u):=by
  obtain ⟨M,hm⟩:=Params.coefficient_bound u.1.1 u.1.2 u.2.2.1
  let K:={u.1} ×ˢ (Icc (-M) M ×ˢ (Icc (-M) M ×ˢ Icc (-M) M))
  have hK:IsCompact K:=isCompact_singleton.prod (isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc))
  apply hK.of_isClosed_subset isClosed_closure
  apply closure_minimal _ hK.isClosed
  intro z hz
  obtain ⟨ha,he,hj⟩:=hm (decode z) (h.pressure hz).1 (congrArg Prod.fst hz.1.symm) (congrArg Prod.snd hz.1.symm) hz.2.1
  exact ⟨hz.1.symm,abs_le.mp ha,abs_le.mp he,abs_le.mp hj⟩
theorem skeleton (hv : v∈shell f u) : u.1=v.1 ∧ u.2.2.1≤v.2.2.1 ∧ 2≤v.2.1:=by
  let P : Set Site:={z | u.1=z.1 ∧ u.2.2.1≤z.2.2.1 ∧ 2≤z.2.1}
  have hp : IsClosed P:=(isClosed_eq continuous_const continuous_fst).inter
    ((isClosed_le continuous_const continuous_snd.snd.fst).inter (isClosed_le continuous_const continuous_snd.fst))
  exact closure_minimal (show room f u ⊆ P from fun z hz=>⟨hz.1,hz.2.1,((decode z).A_gt (h.pressure hz).1).le⟩) hp hv
theorem upper (hv : v∈shell f u) : (decode v).indefinite:=by
  obtain ⟨he,_,ha⟩:=h.skeleton hv
  obtain ⟨w,hw⟩:=h.entry
  have hp:=hw.2.2.1.1.2
  change 0<w.1.2 ∧ 0<w.1.1 ∧ w.1.1<1 at hp
  rw [←hw.1,he] at hp
  exact ⟨lt_of_lt_of_le two_pos ha,hp⟩
end Bed
theorem closes (h : v∈shell f u) : Close f v:=(mem_closure_iff_frequently.mp h).mono fun _ h=>h.2.2.2

theorem hv_near {p : Site→ℝ} {u : Site} {f : Coeff} (hv : v∈shell f u)
    (hc : ContinuousAt p v) (hp : ∀ w∈room f u,0≤p w) : 0≤p v:=by
  by_contra! hn
  obtain ⟨_,hw,ht⟩:=((mem_closure_iff_frequently.mp hv).and_eventually (hc.eventually_lt_const hn)).exists
  exact ht.not_ge (hp _ hw)
theorem Bed.well (h : Bed f u) (hv : v∈shell f u):High (decode v):=by
  obtain ⟨he,_,ha⟩:=h.skeleton hv
  have hw:=h.upper hv
  have hB:=at_beta hw.2.2.1 hw.1
  have hC:=at_theta hw.2.2.1 hw.2.2.2
  have hd : ContinuousAt (fun w:Site=>(decode w).β-(1+(decode w).A)*(decode w).θ) v:=
    hB.sub ((continuousAt_const.add continuousAt_snd.fst).mul hC)
  have hb:=hv_near hv hd (fun _ hw=>sub_nonneg.mpr (deep_bound (h.pressure hw)).2.2.2)
  have hA:=hv_near hv (at_alpha hw.2.2.1 hw.1) (fun _ hw=>(deep_bound (h.pressure hw)).2.2.1)
  refine ⟨hw,⟨⟨hw.2.2.1,(h.fixed.other he).1,hw.2.1.ne',Saddle.theta_pos _ hw⟩,?_,hA,sub_nonneg.mp hb⟩,?_⟩
  · change 1<v.2.1;linarith only [ha]
  change 1+2*v.1.1<v.2.1
  linarith only [(h.fixed.other he).1,ha]
theorem Bed.excess (h : Bed f u) (hv : v∈shell f u) : Excess v:=by
  have hm:=h.well hv
  have hq:=hm.mode.2.2.1
  have hA:=hm.mode.1
  have hb:=at_beta hq hA
  have hC:=at_theta hq hm.mode.2.2.2
  have hc : ContinuousAt (fun w:Site=>(decode w).β-(1+(decode w).A)*125*(decode w).k*(decode w).θ/32) v:=by
    have hk : ContinuousAt (fun w:Site=>(decode w).k) v:=continuousAt_const.sub continuousAt_fst.fst
    exact hb.sub (((((continuousAt_const.add continuousAt_snd.fst).mul continuousAt_const).mul hk).mul hC).div_const _)
  have he:=hv_near hv hc (fun _ hw=>sub_nonneg.mpr (h.pressure hw).2.le)
  have ht:=hm.bound.1.2.2.2
  have hk:=(decode v).k_gt hm.bound.1.2.1
  unfold Excess
  linarith only [he,mul_pos (mul_pos (by linarith only [hA]:0<1+(decode v).A) ht)
      (show 0<125*(decode v).k-32 by linarith only [hk])]

def PairModel:Set Coeff:={f|∃ v,Fixed v ∧ Place v ∧ f=F v ∧ f∈U ∧ (field f).cycles.encard=2}
def PairsJoin:=∀ f∈PairModel,∀ g∈PairModel,JoinedIn U f g
theorem model_bed (h:f∈PairModel):∃ u,Bed f u:=by
  obtain ⟨v,hv,hp,rfl,he,hc⟩:=h
  exact ⟨v,hv,⟨v,rfl,le_rfl,hp,JoinedIn.refl he⟩,hc⟩
end Chambers.Sct.Jump.Shoal
