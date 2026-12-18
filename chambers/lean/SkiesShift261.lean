import SkiesStepFrame261

/-! Orbit retention and inward trapping under strict
affine rotation in the two relevant regions. -/
open Set Function
noncomputable section
namespace Chambers.Skies.TiltStep
open Chambers.Affine Wheel Trine
variable {w z : Data} {g d K R X b c n : ℝ} {r : Par} {M : Matrix2} {u : Plane}

theorem offMark {q : Plane} (hg : g≠0) (hq : q≠point g) : q.1/g≠1 ∨ g*q.2≠ -1 := by
  by_contra! hh
  apply hq
  rw [←xy_fst hg q,hh.1,hh.2];rfl
theorem split_one (w : Data) (q : Plane) : w.arcSplit (q,1)=w.splitLine q := by
  unfold Data.arcSplit Data.splitLine;dsimp;ring
theorem west_pt (w : Data) : w.p=point (-w.A) := by rw [w.pole];simp [point,xy]
theorem east_pt (w : Data) : w.r=point w.v := by rw [w.mark];simp [point,xy]
theorem secure {f g : Coeff} {a x : Plane} (hz : vel f a=0)
    (hr : x≠a → wedge (act M (vel f x)) (vel g (act M x+u))<0) :
    (vel g (act M x+u)=0 → x=a) ∧ wedge (act M (vel f x)) (vel g (act M x+u))≤0 := by
  by_cases he : x=a
  · exact ⟨fun _=>he, by rw [he,hz,act_zero];simp [wedge]⟩
  have hh := hr he
  refine ⟨fun he=>?_,hh.le⟩
  simp [he,wedge] at hh

theorem east_car (hw : w.Roots) (hz : z.Roots) (ha : w.Active) (ht : 0<w.U₂ w.v) (ht' : 0<z.U₂ z.v)
    (hM : 0<determinant M) (hp : act M w.r+u=z.r)
    (hc : ∀x,x.2<0 → 0<w.splitLine x → x≠w.r → wedge (act M (vel w.f x)) (vel z.f (act M x+u))<0)
    (hu : ∀x,x.2<0 → 0<w.arcSplit (x,0) → wedge (act M (hom w.f x 0)) (hom z.f (act M x) 0)<0) :
    z.Right := by
  obtain ⟨a,hb⟩ := lift_frame (change_spec M u w.f hM.ne') z.f
  have hd := hb.eigenvalues w.r
  rw [hp] at hd
  have ht'' : 0<tr a w.r := by rw [←hd.1,hz.east_sign];exact div_pos ht' hz.v
  have hh : Tests.Present (field a) w.r := by
    apply hw.from_active ha ht ((frame_zeros hb _).mp (hp.symm ▸ hz.zn.2.2))
      (hd.2 ▸ hz.marked.2.2.2) ht'' (simple_push hb.inverse hz.regular_roots) (mt hb.infinity hz.chart.infty.1)
    · intro x hx hl
      obtain ⟨he,hp⟩ := secure hw.zn.2.2 (hc _ hx hl)
      rw [hb.forward,act_wedge] at hp
      exact ⟨fun hh=>he ((frame_zeros hb _).mpr hh),nonpos_of_mul_nonpos_right hp hM⟩
    intro x hx hl _
    have hi := hu _ hx hl
    rw [hb.boundary,act_wedge] at hi
    exact neg_of_mul_neg_right hi hM.le
  have he := present_push hb hh
  rw [hp] at he;exact he

theorem east_shift (hw : w.Roots) (hz : z.Roots) (ha : w.Active) (ht : 0<w.U₂ w.v) (ht' : 0<z.U₂ z.v)
    (hi : Input w w.v r b c) (ho : Output z z.v r 0 b c)
    (hl : 1<l r) (hd : 0<alpha r) (hf : Favor r b c) : z.Right := by
  have hp : act (frame r w.v z.v) w.r+basePt r z.v=z.r := by
    rw [east_pt,east_pt,point_id _ hw.v.ne' hz.v.ne']
  have he (x : Plane) (s : ℝ) (hs : 0≤s) (hx : x.2<0) (hu : 0<w.arcSplit (x,s))
      (hm : x.1/w.v≠s ∨ w.v*x.2≠ -s) :
      wedge (act (frame r w.v z.v) (hom w.f x s)) (hom z.f (act (frame r w.v z.v) x+s • basePt r z.v) s)<0 := by
    have hi' : Fit w w.v (k r) (p r) (F r) b c := hi
    rw [←xy_fst hw.v.ne' x,hi'.split] at hu
    have ht := hf _ _ _ hs (mul_neg_of_pos_of_neg hw.v hx) (pos_of_mul_pos_right hu hw.v.le) hm
    rw [velocity hw hz hi ho]
    exact mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (neg_neg_of_pos (mul_pos hw.v hz.v)) (sub_pos.mpr hl)) ht
  refine east_car hw hz ha ht ht' (direct hw.v.ne' hz.v.ne' hd) hp ?_ ?_
  · intro x hx hl he'
    rw [east_pt] at he'
    simpa only [one_smul,vel] using he _ 1 zero_le_one hx ((split_one _ _).symm ▸ hl) (offMark hw.v.ne' he')
  intro x hx hl
  have hm : w.v*x.2≠ -(0:ℝ) := by rw [neg_zero];exact (mul_neg_of_pos_of_neg hw.v hx).ne
  simpa only [zero_smul,add_zero] using he _ 0 le_rfl hx hl (.inr hm)

theorem west_shift {S : Set Plane} (hw : w.Roots) (hz : z.Roots) (ha : Binest.Circle w.f w.p S)
    (ht : w.d<0) (ht' : z.d<0) (hi : Input w (-w.A) r b c) (ho : Output z (-z.A) r n b c)
    (hl : 1<l r) (hd : 0<alpha r) (hf : ∀x∈Binest.Disk w.p S,x≠w.p →
      0<actual r n b c (x.1/(-w.A)) ((-w.A)*x.2) 1) : z.Left := by
  have hg := neg_ne_zero.mpr hw.posA.ne'
  have hv := neg_ne_zero.mpr hz.posA.ne'
  have hp : act (frame r (-w.A) (-z.A)) w.p+basePt r (-z.A)=z.p := by
    rw [west_pt,west_pt,point_id _ hg hv]
  have ht'' : 0<(-w.A)*(-z.A) := by rw [neg_mul_neg];exact mul_pos hw.posA hz.posA
  have hh := hw.cartW ha ht hz ht' (direct hg hv hd) hp (fun x hx=>secure hw.zn.1 (by
    intro he
    have hi := velocity hw hz hi ho x 1
    rw [one_smul] at hi
    unfold vel;rw [hi]
    exact mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (neg_neg_of_pos ht'') (sub_pos.mpr hl)) (hf _ hx he)))
  obtain ⟨K,hK,_⟩ := hh
  exact .inr ⟨K,hK.orbit,hK.around⟩
end Chambers.Skies.TiltStep