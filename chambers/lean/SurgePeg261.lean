import SurgeTrack261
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
namespace Trip
variable (w:Trip f q C r m)
theorem fork: (Tendsto w.point tail (𝓝 m) ∧ tr (F q C r) m=0) ∨
    ∃x G,Tendsto w.x tail (𝓝 x) ∧ Red q C r m x G:=by
  obtain ⟨z,hz,⟨he,ht⟩|⟨G,hG,ha⟩⟩:=w.ends
  · exact .inl ⟨he ▸ hz,ht⟩
  right
  let x:=z.1-m.1
  have hn:Tendsto w.x tail (𝓝 x):=by
    have ht:=hz.fst_nhds.sub w.marks.fst_nhds
    simpa [point,launch,x] using ht
  have hh:z=launch m x:=by
    apply Prod.ext
    · simp [x,launch]
    simp only [launch,Prod.snd_add,add_zero]
    exact tendsto_nhds_unique hz.snd_nhds (by simpa [point,launch] using w.marks.snd_nhds)
  rw [hh] at ha
  have hs:=w.camp.room.surround hG
  have hx:0<x:=by
    apply lt_of_le_of_ne (ge_of_tendsto hn (.of_forall (fun i=>(w.red i).hit.1.pos.le)))
    intro he
    rw [←he,launch,show ((0,0):Plane)=0 from rfl,add_zero] at ha
    exact hs.1 ha
  have he: (field (F q C r)).eval m=0:=(field_eval ..).trans w.camp.zero
  have hv: (field (F q C r)).T (1,0)=0:=horizon (chart q C r)
  have hl:=disk_return hG hs he hv hx ha _ ⟨hx,le_rfl⟩
  have hd:=periodic_fixed hG hs he hv hx ha
  refine ⟨x,G,hn,⟨hl,sub_eq_zero.mpr hd⟩,?_,hG,ha⟩
  rw [←speed he hl]
  apply ge_of_tendsto ((measured he hl).tendsto.comp ((w.fields.prodMk_nhds w.marks).prodMk_nhds hn))
  filter_upwards [] with i
  simp only [comp_apply,flow,speed (Loaded_good (w.haul i).loaded).1 (w.red i).hit.1]
  exact (w.red i).up
theorem appeal (he:m=root q r) (hb:b r=0):Tendsto w.point tail (𝓝 m):=by
  rcases w.fork with h|⟨x,G,_,h⟩
  · exact h.1
  exfalso
  let p:=chart q C r
  have ht:=w.camp.area.small
  have hm:p.field.eval m=0:=(field_eval (F q C r) _).trans w.camp.zero
  have hk:m.2=p.K:=congrArg Prod.snd he
  have hx:x∈hits p.field m:=h.hit
  have hd:0≤deriv (Confinement.delta p.field m) x:=h.up
  rw [delta_eq hx.1 hm,sub_nonneg] at hd
  have hf:p.field.FirstHit (markRay m) (launch m x) (launch m x):=by
    simpa only [sub_eq_zero.mp hx.2] using hx.1.hit
  obtain ⟨_,g,_,hv⟩:=DoubleParams.graph_of_hit ht.hp hm w.camp.top hx.1.pos hf
  have hu:=encode (C:=C) w.camp.area.lo w.camp.area.zone
  have hp:p.U=a r:=congrArg a hu
  have hn: -p.V=0:=(congrArg b hu).trans hb
  rw [hv,←Real.exp_zero,Real.exp_le_exp] at hd
  exact hd.not_gt (g.small_positive_attracts ht.hp ht.hq ht.hQ ht.hL hk.le (hp.symm ▸ w.camp.area.base) (neg_eq_zero.mp hn).ge)
end Trip
end Chambers.Rock.Surge