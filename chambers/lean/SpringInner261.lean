import SpringLyap261
open Set Filter Function
open scoped Topology ContDiff
noncomputable section
namespace Chambers.Rock.Spring
open Offset (Raw)
open FourCycles Confinement One.Stable Ascend
open Ascend.Basin.Peak (tail tail_le)
open Ascend.Basin.Vale (passes passage pace)
open Surge.Fold (Book point)
open Surge.Fold.Book (W V)
open Ascend.Basin.Shove (Key)
variable {f:Coeff} {p:Raw} {m:Plane} {G:Set Plane} {x y s t M N:ℝ} {v:Key}
theorem precedes (hg:m∈(field f).good) (ht:0<(field f).trace m) (hh:(field f).T (1,0)=0)
    (hx:x∈hits (field f) m) (hd:0<deriv (Confinement.delta (field f) m) x):
    ∃z∈hits (field f) m,z<x:=by
  obtain ⟨G,hG,hr⟩:=hx.1.orbit hg.1 (sub_eq_zero.mp hx.2)
  have he:launch m x∈G:=(hG.symm.subset (mem_singleton _)).1
  have hb:=disk_return hr.periodic (periodic_inside hr.periodic hg hh he) hg.1 hh hx.1.pos he
  have ha:=eventually_nhdsWithin_sign_eq_of_deriv_pos hd hx.2
  obtain ⟨b,hh',hu⟩:=((ha.filter_mono nhdsWithin_le_nhds).and (Ioo_mem_nhdsLT hx.1.pos)).exists
  rw [sign_neg (sub_neg.mpr hu.2)] at hh'
  have hp:=sign_eq_neg_one_iff.mp hh'
  obtain ⟨a,hk,h⟩:=(((source_sign hg ht).filter_mono nhdsWithin_le_nhds).and (Ioo_mem_nhdsGT hu.1)).exists
  have hl:Switch (field f) m a b:=⟨h.2,fun y hy=>hb y ⟨h.1.trans_le hy.1,hy.2.trans hu.2.le⟩,
    mul_neg_of_pos_of_neg (hk (hb _ ⟨h.1,(h.2.trans hu.2).le⟩)) hp⟩
  obtain ⟨z,hz,ho⟩:=hl.root hg.1
  exact ⟨z,ho,hz.2.trans hu.2⟩
theorem Red.above (h:Red p m x G) (hd:Double p m) (hr:∀z∈Ioc 0 y,HasRay (field p.make) m z)
    (ht:Confinement.delta (field p.make) m y<0):y<x:=by
  have hg:=hd.view.2.2
  have hu:=lt_of_le_of_ne h.up (Surge.simple hd.1.live hg.1 h.hit).symm
  obtain ⟨u,hv,he⟩:=precedes hg (hd.2.trans_eq (field_trace ..).symm) (horizontal p) h.hit hu
  apply lt_of_not_ge
  intro hh
  have hl:x<y:=hh.lt_of_ne (fun ha=>ht.ne (ha ▸ h.hit.2))
  obtain ⟨z,hz,hi⟩:=(((eventually_nhdsWithin_sign_eq_of_deriv_pos hu h.hit.2).filter_mono nhdsWithin_le_nhds).and
    (Ioo_mem_nhdsGT hl)).exists
  rw [sign_pos (sub_pos.mpr hi.1)] at hz
  have hs:Switch (field p.make) m z y:=⟨hi.2,fun a ha=>hr _ ⟨(h.hit.1.pos.trans hi.1).trans_le ha.1,ha.2⟩,
    mul_neg_of_pos_of_neg (sign_eq_one_iff.mp hz) ht⟩
  have hn:((field p.make).nest m).encard=2:=congrArg Prod.snd hd.1.full
  obtain ⟨a,ha,hk⟩:=hs.root hg.1
  rw [(exact_two (horizontal p) hg hd.1.trace hn.le hv h.hit he.ne).1] at hk
  change a=u ∨ a=x at hk
  exact hk.elim (he.trans (hi.1.trans ha.1)).ne' (hi.1.trans ha.1).ne'
theorem Dock.small (h:Dock f p M N m) (w:Fleet f p m):¬Tendsto w.point tail (𝓝 m):=by
  intro hf
  have hu: (field p.make).eval m=0:=(field_eval ..).trans h.zero
  have ht:=Chambers.Hopf.zeroTrace h.flat h.pos
  obtain ⟨r,hr⟩:=Slope.ray h.family.leading.1 h.family.leading.2.1
  have hd:=Slope.first_neg h hr
  open FourCycles.Focus.General in
  let P:LyapOrder (field p.make) m 2:=order ht (F4 _) (right_ne_zero_of_mul hd.ne)
  have hp:P.c<0:=by
    have hh:=ht.wpos
    exact mul_neg_of_pos_of_neg (div_pos hh (sq_pos_of_pos hh)) (neg_of_mul_neg_right hd (by norm_num))
  obtain ⟨L,hL,ha⟩:=FourCycles.Confinement.Hopf.band_birth (n:=1) P ht hu zero_lt_one
  obtain ⟨y,hy,hz⟩:=Chambers.Hopf.stable_test P ht (mul_pos_of_neg_of_neg hp neg_one_lt_zero) hL
  have hx:Tendsto w.x tail (𝓝 0):=by
    simpa [Fleet.point,launch] using hf.fst_nhds.sub w.marks.fst_nhds
  have hv:=w.fields.prodMk_nhds w.marks
  obtain ⟨i,⟨hh,hi⟩,hk⟩:=((hv.eventually (((Chambers.Hopf.params.tendsto (p.make,m)).eventually ha).and hz)).and
    (hx.eventually (Iio_mem_nhds hy.1))).exists
  have hab:=(w.haul i).1
  simp only [Flow.field_coefficients] at hh
  have h₁:=hi hab.1.zero
  rw [mul_neg_one,neg_pos] at h₁
  exact (show w.x i<y from hk).not_ge ((w.red i).above hab
    (fun _ h=>(hh hab.view.2.2.1).1 _ ⟨h.1,h.2.trans_lt hy.2⟩) h₁).le
end Chambers.Rock.Spring