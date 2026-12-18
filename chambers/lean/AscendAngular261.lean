import AscendSector261

/-! The one-direction cleared mark belongs to the high negative
band. Its angular tag is invariant in all canonical charts. -/
open Filter Set
open scoped Topology
noncomputable section
namespace Chambers.Bautin
open Chambers.Affine
variable {f g : Coeff} {M : Matrix2} {p : Plane} {s q c : ℝ} {z : Mark}

theorem mirror_angular (f : Coeff) : angularTag (reflect f)=angularTag f := by
  have h : Chambers.delta (reflect f)=Chambers.delta f := by
    simp [Chambers.delta,Binary.delta,reflect];ring
  change (if _<Chambers.delta (reflect f) then 3 else 1)=(if _<Chambers.delta f then 3 else 1)
  rw [h]

theorem scaled_angular (f : Coeff) (hs : s≠0) : angularTag (s • f)=angularTag f := by
  have h : Chambers.delta (s • f)=s^4*Chambers.delta f := by
    simp [Chambers.delta,Binary.delta];ring
  change (if 0<Chambers.delta (s • f) then 3 else 1)=(if 0<Chambers.delta f then 3 else 1)
  simp only [h,mul_pos_iff_of_pos_left (show 0<s^4 by positivity)]

theorem pushed_angular (h : Pushes M p f g) (hi : ¬badInfinity f) : angularTag f=angularTag g := by
  rcases lt_or_gt_of_ne h.nonsingular with hd|hd
  · have hh := Node.Elliptic.direct_tags (h.comp (mirror_push g)) hi (by
      rw [det_comp]
      exact mul_pos_of_neg_of_neg (by norm_num [mirror2,Affine.determinant,wedge]) hd)
    exact hh.2.trans (mirror_angular g)
  exact (Node.Elliptic.direct_tags h hi hd).2

theorem angular_data (hz : z∈Weak) : angularTag z.1=angularTag (F (data z).1) := by
  obtain ⟨hd,he⟩ := data_chart hz
  have hg : good z.1 := hz.2.2.2.2.2.2.2
  generalize data z=y at hd he ⊢
  rcases y with ⟨a,x,r,k,w,p⟩
  rw [←he] at hg ⊢
  obtain ⟨ha,hx,_,hk,hw,_⟩ := hd
  change x ≠ 0 at hx
  change k<0 at hk
  change 0<w at hw
  have hs := build_spec (p:=p) (r:=r) (w:=w) (C:=mode a x) hk.ne
  have hm := normal_push a hx hw.ne'
  exact (pushed_angular (hs.inverse.comp hm) hg.1).trans (scaled_angular _ hw.ne')

theorem Wide.angular_back (h : Wide q c) (hg : good (F (pick q c))) :
    angularTag (F (pick q c))=angularTag (model (opposite q c)) := by
  have hi := push_good h.horizontal_push.inverse hg
  exact (pushed_angular h.horizontal_push.inverse hg.1).trans
    ((scaled_angular _ h.nz).symm.trans (pushed_angular h.toRange.push (smul_good h.nz hi).1))

theorem only_one (hz : z∈Weak) (ht : angularTag z.1=1) : (data z).1∈BautinBands.canonicalBand .one := by
  let a := (data z).1
  have h : a∈BautinBands.canonical := (data_chart hz).1.1
  have hF : good (F a) := (good_iff a h.1).mpr h
  have hv : Chambers.delta (F a)<0 := AlignTrio.delta_neg hF.1 ((angular_data hz).symm.trans ht)
  rw [angular] at hv
  let i := lab ⟨z,hz⟩
  have hi : z∈region i := (belongs ⟨z,hz⟩ i).mpr rfl
  have ha : a∈BautinBands.canonicalBand i := ((region_iff _ _).mp hi).2
  have htag := congrArg (fun v => v.2.2) (BautinBands.signature_eq ha)
  simp only [BautinBands.signature,ite_eq_right (not_lt.mpr hv.le)] at htag
  have he : i=BautinBands.Row.one := by
    generalize i=j at htag ⊢
    cases j <;> simp [BautinBands.table] at *
  rwa [he] at ha

theorem only_high (hz : z∈Cleared) (ht : angularTag z.1=1) : z∈cap (.inr .high) := by
  obtain ⟨hd,he⟩ := data_chart hz.1
  let a := (data z).1
  have ha : a∈BautinBands.canonical := hd.1
  have hg : good (F a) := (good_iff a ha.1).mpr ha
  have ho : angularTag (F a)=1 := (angular_data hz.1).symm.trans ht
  have ht : BautinBands.T a.1 a.2<0 := (only_one hz.1 ht).2.1.2
  have hb : a.2<0 := ((mul_pos_iff.mp ha.1).resolve_left fun h => ht.not_gt h.2).1
  obtain ⟨q,c,h,hc⟩ := extract hb ht
  rw [←hc] at hg ho ha
  have hu := (h.good_iff.mpr (h.canonical.mp ha)).1
  have hn := AlignTrio.delta_neg hu ((h.angular_back hg).symm.trans ho)
  have hgap : 1/4<gap q c := by
    have hh := mul_neg_of_neg_of_pos hn (sq_pos_of_pos h.lower)
    rw [h.delta] at hh
    linarith only [neg_of_mul_neg_right hh (sq_nonneg (1-q))]
  have hs : (q,gap q c)∈Rail.high.strip :=
    ⟨⟨h.large,h.upper⟩,hgap,fun _ _ hp => hgap.not_gt (window h.pos hp).1⟩
  have hj : a∈Rail.high.patch := ⟨(q,gap q c),hs,by unfold point;rw [h.colored,hc]⟩
  exact ⟨data z,⟨hj,hd.2⟩,he⟩

end Chambers.Bautin
