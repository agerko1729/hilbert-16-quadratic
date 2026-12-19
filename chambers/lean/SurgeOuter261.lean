import SurgeCatch261
open Set Filter Function
open scoped Topology ContDiff
noncomputable section
namespace Chambers.Rock.Surge
open FourCycles (DoubleParams)
variable {p:DoubleParams} {q C:ℝ} {m:Plane} {r:Slice}
open FourCycles Confinement One.Stable Ascend
variable {f:Coeff} {x:ℝ} {G:Set Plane}
open Ascend.Basin.Peak (tail tail_le)
open Ascend.Basin.Vale (passes passage pace)
theorem simple (hg:f∈U) (he:(field f).eval m=0) (hx:x∈hits (field f) m):
    deriv (Confinement.delta (field f) m) x≠0:=by
  intro hn
  rw [delta_eq hx.1 he,sub_eq_zero] at hn
  obtain ⟨G,_,hr⟩:=hx.1.orbit he (sub_eq_zero.mp hx.2)
  exact (regular_iff _).mp hg (.inr (.inr (.inl ((Return.neutral_iff_return _).mpr ⟨G,_,_,hr,hn⟩))))
theorem precedes (hg:m∈(field f).good) (ht:(field f).trace m<0) (hh:(field f).T (1,0)=0)
    (hx:x∈hits (field f) m) (hd:deriv (Confinement.delta (field f) m) x<0):
    ∃ z∈hits (field f) m,z<x:=by
  obtain ⟨G,hG,hr⟩:=hx.1.orbit hg.1 (sub_eq_zero.mp hx.2)
  have he:launch m x∈G:=(hG.symm.subset (mem_singleton _)).1
  have hb:=disk_return hr.periodic (periodic_inside hr.periodic hg hh he) hg.1 hh hx.1.pos he
  obtain ⟨b,hb',hu⟩:=(((eventually_nhdsWithin_sign_eq_of_deriv_neg hd hx.2).filter_mono nhdsWithin_le_nhds).and
    (Ioo_mem_nhdsLT hx.1.pos)).exists
  rw [sign_pos (sub_pos.mpr hu.2)] at hb'
  have hp:=sign_eq_one_iff.mp hb'
  obtain ⟨a,ha,h⟩:=(((sink_sign ⟨hg,ht⟩).filter_mono nhdsWithin_le_nhds).and (Ioo_mem_nhdsGT hu.1)).exists
  have hk:Switch (field f) m a b:=⟨h.2,fun y hy=>hb y ⟨h.1.trans_le hy.1,hy.2.trans hu.2.le⟩,
    mul_neg_of_neg_of_pos (ha (hb _ ⟨h.1,(h.2.trans hu.2).le⟩)) hp⟩
  obtain ⟨z,hz,ho⟩:=hk.root hg.1
  exact ⟨z,ho,hz.2.trans hu.2⟩
theorem Carries.outer (w:Carries f q C r m) (h:Red q C r m x G):
    ∃ b∈hits (field (F q C r)) m,x<b ∧ deriv (Confinement.delta (field (F q C r)) m) b<0:=by
  have hg:=Loaded_good w.loaded
  have ht:= (field_trace ..).trans_lt w.sink
  have hh: (field (F q C r)).T (1,0)=0:=horizon (chart q C r)
  have he:((field (F q C r)).nest m).encard=2:=congrArg Prod.snd w.loaded.full
  obtain ⟨b,hb,hd⟩:=changes hg hh ht.ne he false
  have hd':deriv (Confinement.delta (field (F q C r)) m) b<0:=lt_of_le_of_ne hd (simple w.loaded.live hg.1 hb)
  obtain ⟨a,ha,hl⟩:=precedes hg ht hh hb hd'
  refine ⟨b,hb,?_,hd'⟩
  have hu:= (exact_two hh hg w.loaded.trace he.le ha hb hl.ne).1
  have hi:=h.hit
  rw [hu] at hi
  rcases hi with hi|hi
  · exact hi.trans_lt hl
  exact (hd'.not_ge (hi ▸ h.up)).elim
end Chambers.Rock.Surge