import SctJumpPair261

/-! At fixed homogeneous coefficients the
    two-orbit members with e bounded below
    have compact closure in the chart. -/
open Set Filter Function
open scoped Topology
noncomputable section
namespace Chambers.Sct.Jump
open FourCycles Confinement
variable {a : Site→Plane} {u v : Site} {x : ℝ} {f : Coeff}

theorem Outer.deep (k : Outer a v x) (hf : Fixed v) : Sct.deep (decode v):=by
  have h:=k.frame
  obtain ⟨G,hG,hr⟩:=k.hit.ray.orbit h.zero k.hit.fix
  have he:=h.sink.1.surrounds _ hr.periodic
  have hn:=Ascend.strong_orbit hr.periodic h.zero (horiz _) h.tr_neg.ne he
  have ht:=k.down
  rw [dr_eq (h.at_hit k.hit).differentiableAt,delta_eq k.hit.ray h.zero,sub_neg] at ht
  exact ChamberInputs.indefinite_sink h.range (fun _ _ _=>hf.2)
    ⟨h.good k.hit,h.tr_neg⟩ h.pos hn hr ht.le

def Place (v : Site) := (decode v).indefinite ∧ ∃ m,0<m.2 ∧ loneSink (F v) m
theorem Place.make (h : Place v) (hc : ¬circuit (F v)) : ∃ a,Frame v a:=by
  obtain ⟨hp,m,hm,hs⟩:=h
  obtain ⟨a,he,ha,he'⟩:=branch hp.2.2.1 hm hs.1
  exact ⟨a,hp,by rwa [he],hc,by rwa [he],ha,he'⟩
theorem Frame.place (h : Frame v a) : Place v:=⟨h.range,_,h.pos,h.sink⟩
theorem Place.deep (h : Place v) (hf : Fixed v) (hu : F v∈U) (ho : (field (F v)).cycles.encard=2) :
    Sct.deep (decode v):=by
  obtain ⟨a,ha⟩:=h.make (fun he=>no_event hu (.inr (.inr (.inr he))))
  obtain ⟨_,hk⟩:=ha.outer hu ho
  exact hk.deep hf

def room (f : Coeff) (u : Site) := {v | u.1=v.1 ∧ u.2.2.1≤v.2.2.1 ∧ Place v ∧ JoinedIn U f (F v)}
def shell (f : Coeff) (u : Site):=closure (room f u)
theorem Fixed.other (h : Fixed u) (he : u.1=v.1):Fixed v:=by
  unfold Fixed FourCycles.Params.nonexceptional decode at *
  simpa only [he] using h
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

theorem model_bed {g : Coeff} (h : g∈PairModel):∃ u,Bed g u:=by
  obtain ⟨p,m,h,rfl,hg,ho⟩:=h
  exact ⟨recode p,⟨h.2.2.1.1.2.1.2.1,h.2.1⟩,
    ⟨recode p,rfl,le_rfl,⟨h.1,_,h.2.2.2.1,h.2.2.2.2⟩,JoinedIn.refl hg⟩,congrArg Prod.fst ho⟩
end Chambers.Sct.Jump
