import SurgeWitness261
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
theorem Wing.lower (h:Carries f q C r m) {y:ℝ} (hr:∀z∈Ioc 0 y,HasRay (field (F q C r)) m z)
    (ht:0<Confinement.delta (field (F q C r)) m y):Wing q C r m y:=by
  obtain ⟨x,G,hx⟩:=h.red
  obtain ⟨b,hb,h₁,hd⟩:=h.outer hx
  refine ⟨b,hb,lt_of_not_ge fun hh=>?_⟩
  have hl:b<y:=hh.lt_of_ne (fun he=>ht.ne' (he ▸ hb.2))
  obtain ⟨z,hz,hi⟩:=(((eventually_nhdsWithin_sign_eq_of_deriv_neg hd hb.2).filter_mono nhdsWithin_le_nhds).and
    (Ioo_mem_nhdsGT hl)).exists
  rw [sign_neg (sub_neg.mpr hi.1)] at hz
  have hs:Switch (field (F q C r)) m z y:=⟨hi.2,fun a ha=>hr _ ⟨(hb.1.pos.trans hi.1).trans_le ha.1,ha.2⟩,
    mul_neg_of_neg_of_pos (sign_eq_neg_one_iff.mp hz) ht⟩
  have hg:=Loaded_good h.loaded
  have hu:((field (F q C r)).nest m).encard=2:=congrArg Prod.snd h.loaded.full
  obtain ⟨a,ha,hk⟩:=hs.root hg.1
  rw [(exact_two (f:=F q C r) (horizon (chart q C r)) hg h.loaded.trace hu.le hx.hit hb h₁.ne).1] at hk
  change a=x ∨ a=b at hk
  exact hk.elim (h₁.trans (hi.1.trans ha.1)).ne' (hi.1.trans ha.1).ne'
theorem Trip.signal (w:Trip f q C r m) (he:m=root q r) (hb:b r=0) (hg:0<gap q C r):w.Witness:=by
  have ht:=Chambers.Hopf.zeroTrace (he.symm ▸ w.camp.area.flat hb) w.camp.room.det
  have hd:0<Chambers.Hopf.first (F q C r) m:=by
    rw [he,w.camp.area.turnRoot hb]
    have hk:=w.camp.area.k
    have hu:=w.camp.area.T
    have hh:=w.camp.area.bright hb
    positivity
  open FourCycles.Focus.General in
  let P:LyapOrder (field (F q C r)) m 2:=order ht (F4 _) (right_ne_zero_of_mul hd.ne')
  have hp:0<P.c:=by
    have hh:=ht.wpos
    exact mul_pos (div_pos hh (sq_pos_of_pos hh)) (pos_of_mul_pos_right hd (by norm_num))
  have hu: (field (F q C r)).eval m=0:=(field_eval ..).trans w.camp.zero
  obtain ⟨L,hL,ha⟩:=FourCycles.Confinement.Hopf.band_birth (n:=1) P ht hu zero_lt_one
  obtain ⟨y,hy,hz⟩:=Chambers.Hopf.stable_test P ht (mul_pos hp one_pos) hL
  have hm:∀ᶠ z in 𝓝 (F q C r,m),vel z.1 z.2=0 →
      (∀ a∈Ioc 0 y,HasRay (field z.1) z.2 a) ∧ 0<Confinement.delta (field z.1) z.2 y:=by
    filter_upwards [(Chambers.Hopf.params.tendsto (F q C r,m)).eventually ha,hz] with v h u he
    simp only [Flow.field_coefficients] at h
    refine ⟨fun _ hk=>(h ((field_eval ..).trans he)).1 _ ⟨hk.1,hk.2.trans_lt hy.2⟩,?_⟩
    have hh:=u he
    rw [mul_one] at hh;exact hh
  have hk:=(mem_of_mem_nhds hm) w.camp.zero
  refine ⟨y,⟨hk.1 y ⟨hy.1,le_rfl⟩,hk.2⟩,?_⟩
  filter_upwards [(w.fields.prodMk_nhds w.marks).eventually hm] with i a
  obtain ⟨b,c⟩:=a (w.haul i).loaded.zero
  exact Wing.lower (w.haul i) b c
end Chambers.Rock.Surge