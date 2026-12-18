import AscendDuetValid261

/-! An exterior sign and one positive sample suffice for two
    strict sink-side crossings. -/
open Set Filter
open scoped Topology
noncomputable section
namespace Chambers.Ascend.Duets
open FourCycles Confinement Restoration One.Stable
open Bautin (model)
open Fence.Port (Pair)
variable {p : Params} {m : Plane} {r R : ℝ} {b : Positive.Profile}

def Pulse (p : Params) (m : Plane) :=
  ∃R,Stem p m R ∧ D p m R<0 ∧ ∃I∈Ioo 0 R,0<D p m I

theorem Pulse.pair (h : Pulse p m) (hz : p.field.eval m=0) (hy : 0<m.2) (ht : p.field.trace m<0) :
    Nonempty (Pair p m) := by
  obtain ⟨R,hs,hR,L,hL,hl⟩ := h
  obtain ⟨x,hx,h₁⟩ := intermediate_value_Ioo' hL.2.le (span_cont hz (hs.part hL.1)) ⟨hR,hl⟩
  have ha : Cross p m x := ⟨hz,hy,hs _ ⟨hL.1.trans hx.1,hx.2.le⟩,sub_eq_zero.mp h₁⟩
  have hg := enclosed_good ha.surrounds hz
  obtain ⟨t,ht,hu⟩ := ((show ∀ᶠ t in 𝓝[>] (0:ℝ), t∈Ioo 0 L from Ioo_mem_nhdsGT hL.1).and
    ((sink_sign ⟨hg,ht⟩).filter_mono nhdsWithin_le_nhds)).exists
  have hv : Span p m t L := fun y hy => hs _ ⟨ht.1.trans_le hy.1,hy.2.trans hL.2.le⟩
  obtain ⟨y,hh,h₂⟩ := intermediate_value_Ioo ht.2.le (span_cont hz hv) ⟨hu (hv _ ⟨le_rfl,ht.2.le⟩),hl⟩
  exact ⟨⟨y,x,⟨hz,hy,hv _ (Ioo_subset_Icc_self hh),sub_eq_zero.mp h₂⟩,ha,hh.2.trans hx.1⟩⟩

theorem Banks.after (h : Banks p b m) (ht : p.field.trace m<0) (v : Pair p m) (ho : v.hi<R)
    (hu : Span p m v.hi R) : D p m R<0 := by
  have hg := enclosed_good v.left.surrounds h.zero
  have hn {x y z : ℝ} : Cross p m x → Cross p m y → Cross p m z → x<y → y<z → False :=
    ChamberInputs.DriveTest.no_three h.cold.repr (h.shift ht) ⟨hg,ht⟩
  obtain ⟨L,hL,h₁⟩ := ((show ∀ᶠ t in 𝓝[>] (0:ℝ), t∈Ioo 0 v.lo from Ioo_mem_nhdsGT v.left.ray.pos).and
    ((sink_sign ⟨hg,ht⟩).filter_mono nhdsWithin_le_nhds)).exists
  have hs := disk_return v.right.periodic v.right.surrounds h.zero (horiz p) v.right.ray.pos v.right.launch_mem
  have hv : ∀r∈Icc L R, HasRay p.field m r := by
    intro r hr
    rcases le_total r v.hi with hi|hi
    · exact hs _ ⟨hL.1.trans_le hr.1,hi⟩
    exact hu _ ⟨hi,hr.2⟩
  have hf : ∀r∈Icc L R,AnalyticAt ℝ (D p m) r := fun r hr => ((hv _ hr).regular h.zero).1.sub analyticAt_id
  have h₂ : D p m v.lo=0 := sub_eq_zero.mpr v.left.fix
  have h₃ : D p m v.hi=0 := sub_eq_zero.mpr v.right.fix
  obtain ⟨x,hx,hzx,hdx⟩ := find_cross true hL.2 (fun y hy => hf y ⟨hy.1,hy.2.trans (v.lt.trans ho).le⟩)
    ⟨(h₁ (hs _ ⟨hL.1,(hL.2.trans v.lt).le⟩)).le,h₂.ge⟩
  have he : x=v.lo := hx.2.eq_of_not_lt (fun hi => hn
    ⟨h.zero,h.upper,hs _ ⟨hL.1.trans_le hx.1,hx.2.trans v.lt.le⟩,sub_eq_zero.mp hzx⟩ v.left v.right hi v.lt)
  subst x
  have hd₁ := lt_of_le_of_ne hdx (h.simple ht v v.left).symm
  obtain ⟨y,hy,hzy,hdy⟩ := find_cross false v.lt (fun y hy => hf y ⟨hL.2.le.trans hy.1,hy.2.trans ho.le⟩)
    ⟨h₂.ge,h₃.le⟩
  have he : v.lo<y := lt_of_le_of_ne hy.1 (fun e => (e ▸ hd₁).not_ge hdy)
  have he : y=v.hi := hy.2.eq_of_not_lt (fun hi => hn v.left
    ⟨h.zero,h.upper,hs _ ⟨v.left.ray.pos.trans he,hy.2⟩,sub_eq_zero.mp hzy⟩ v.right he hi)
  subst y
  have hd₂ := lt_of_le_of_ne hdy (h.simple ht v v.right)
  by_contra! hh
  obtain ⟨z,hz,hzz,hdz⟩ := find_cross true ho (fun y hy => hf y ⟨(hL.2.trans v.lt).le.trans hy.1,hy.2⟩) ⟨h₃.le,hh⟩
  have he : v.hi<z := lt_of_le_of_ne hz.1 (fun e => (e ▸ hd₂).not_ge hdz)
  exact hn v.left v.right ⟨h.zero,h.upper,hu _ hz,sub_eq_zero.mp hzz⟩ v.lt he

end Chambers.Ascend.Duets
