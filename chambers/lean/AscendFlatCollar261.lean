import AscendDualCorner261

/-! An exterior attracting displacement and a negative
interior test produce a full stack on the positive-margin
side. Near a negative weak cubic the test is uniform. -/
open Set Filter
open scoped Topology
noncomputable section
namespace Chambers.Ascend
open FourCycles (Params)
open Bautin (model)
variable {p : Params} {m : Plane} {L X R : ℝ}

theorem Span.light (s : Span p m X R) (hp : LargerSide p) (hz : p.field.eval m=0)
    (hy : 0<m.2) (hL : L∈Ioo 0 X) (hd : FourCycles.Confinement.delta p.field m L<0)
    (hh : 0<height p (base p)) : Nonempty (Stack p m) :=
  wide_pulse hp hz hy hh ⟨hL.2,s.lt⟩ (fun _ h => s.under hz hy _ ⟨hL.1.trans_le h.1,h.2⟩) hd s.inner s.outer

theorem Span.collar (s : Span p (vertex p) X R) (hp : LargerSide p) (hf : Focused p)
    (hn : Hopf.first (model p) (vertex p)<0) :
    ∀ᶠ v in 𝓝 (base p), 0<height p v → Full p v := by
  have hz : vel (model p) (vertex p)=0 := (evalu _ _).symm.trans hf.zero
  have ht : tr (model p) (vertex p)=0 := (trace _ _).symm.trans hf.weak
  have hd : 0<det (model p) (vertex p) := by rw [←field_det,model_field];exact hf.positive
  obtain ⟨L,hL,hδ⟩ := negative_test hz ht hd hn (s.ray X ⟨le_rfl,s.lt.le⟩).pos
  obtain ⟨a,ha,hs,hz,_⟩ := branch (p:=p) (v:=base p) hp.hp.2.2.2 hp.pos hf.zero hf.positive
  have he : (fit p (base p)).field.eval (a (base p))=0 := by simpa [ha] using hf.zero
  have hv : Span (fit p (base p)) (a (base p)) X R := by simpa [ha]
  have hm : 0<(a (base p)).2 := by rw [ha];exact hp.pos
  have hr := hv.under he hm _ ⟨hL.1,(hL.2.trans s.lt).le⟩
  have hh := fixed_ray hs hr he
  have hneg : FourCycles.Confinement.delta (fit p (base p)).field (a (base p)) L<0 := by simpa [ha]
  filter_upwards [continuousAt_fst.eventually_mem (Ioi_mem_nhds (show 0<(base p).1 from hp.pos)),
    hz,hs.continuousAt.snd.eventually_mem (Ioi_mem_nhds hm),
    (beta_cont p (base p) hp.pos).eventually_mem (Ioi_mem_nhds hf.amplitude),
    hv.keep hs he,hh.eventually_mem (Iio_mem_nhds hneg)] with v hA hz hy hb hv hn ht
  exact ⟨hb.le,_,hv.light (larger_fit hp hA) hz hy hL hn ht⟩

end Chambers.Ascend
