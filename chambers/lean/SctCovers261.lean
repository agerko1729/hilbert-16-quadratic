import SctResPath261

/-! All regular pairs in the signed source sector belong
    to the same component. The centered chart remains useful
    on the opposite detuning side. -/
open Set
noncomputable section
namespace Chambers.Sct
open Chambers.Affine
open Node.Elliptic (Sole)
open Perturb (coefficients)
variable {c : RChart} {u v : Plane} {f g : Coeff} {A : Matrix2}

def frame (c : RChart) (u : Plane) : Coeff :=
  ![0,c.d+2*c.q*u.1+c.B*u.2,c.e+c.B*u.1+2*c.C*u.2,c.q,c.B,c.C,0,u.2,u.1,0,1,0]

theorem frame_push (he : c.field.eval u=0) : Pushes Id2 u (frame c u) (coefficients c.field) := by
  apply Binest.push_vel id_pos.ne'
  intro p
  rw [act_id,act_id,←field_eval,Perturb.field_coefficients]
  have he₁ := congrArg Prod.fst he
  have he₂ := congrArg Prod.snd he
  simp [FourCycles.Perko.Chart.field,FourCycles.Field.eval,FourCycles.Poly.eval] at he₁ he₂
  ext <;> simp [FourCycles.Perko.Chart.field,FourCycles.Field.eval,FourCycles.Poly.eval,vel,hom,frame]
  · linear_combination he₁
  linear_combination he₂

theorem reframe (h : Pushes A u f (coefficients c.field)) (hz : vel f 0=0) :
    Pushes A 0 f (frame c u) := by
  have he := frame_push ((center h hz).1)
  apply Binest.push_vel h.nonsingular
  intro p
  rw [add_zero,←act_id (vel _ _),←he.forward,act_id,h.forward]

theorem arrival (h : Pushes A u f (coefficients c.field)) (ho : occupied f 0) :
    c.HasOrbit u := by
  have e := h.sizes_eq 0
  rw [act_zero,zero_add] at e
  obtain ⟨G,hG,_,hs⟩ := occupied_iff.mpr (e ▸ occupied_iff.mp ho)
  rw [Perturb.field_coefficients] at hG
  exact ⟨G,hG.1,hs⟩

theorem Range.ahead (hc : Range c) (hy : 0<u.2) (hv : u.2<v.2)
    (hu : c.field.eval u=0) (he : c.field.eval v=0) : u.1<v.1 := by
  have h₁ := congrArg Prod.snd hu
  have h₂ := congrArg Prod.snd he
  simp [FourCycles.Perko.Chart.field,FourCycles.Field.eval,FourCycles.Poly.eval] at h₁ h₂
  have hn : v.1<0 := neg_of_mul_neg_left (by linarith only [h₂,hc.base]) (hy.trans hv).le
  apply lt_of_mul_lt_mul_right _ hy.le
  linarith only [h₁,h₂,mul_lt_mul_of_neg_left hv hn]

theorem Range.view (hc : Range c) (hy : 0<u.2) (h : Pushes A u f (coefficients c.field))
    (hs : Sole f) (ho : occupied f 0) (hi : ¬badInfinity f) (hl : leadingTag f=0) :
    ∃ r : View, r.Valid ∧ Pushes A 0 f r.f := by
  have he := (center h hs.1).1
  have hh := reframe h hs.1
  have hk := frame_push he
  obtain ⟨v,hv,hv'⟩ := further hc.top he hy (arrival h ho)
  let r : View := (frame c u,v-u)
  have h₁ : 0<r.u.2 := sub_pos.mpr hv
  have h₂ : 0<r.u.1 := sub_pos.mpr (hc.ahead hy hv he hv')
  have hz : vel r.f r.u=0 := by
    have hz := hk.forward (v-u)
    rw [act_id,sub_add_cancel,act_id,←field_eval,Perturb.field_coefficients,hv'] at hz
    exact hz.symm
  refine ⟨r,⟨sole_move hh hs,lead_push hh (leading_of_good_infinity hi),rfl,hy,hc.pos,hc.small,h₁,hz,?_,?_⟩,hh⟩
  · change 0<1*r.u.1+0*r.u.2;simpa using h₂
  obtain ⟨_,_,_,ha⟩ := hs.companion hi hl
  obtain ⟨p,hp⟩ := Wheel.surj_frame hh r.u
  have hneq : p≠0 := by intro hn;rw [hn,act_zero,add_zero] at hp;exact h₁.ne' (congrArg Prod.snd hp)
  rw [←(ha p ((Wheel.frame_zeros hh p).mp (hp ▸ hz))).resolve_left hneq] at ha
  intro q hq
  obtain ⟨s,rfl⟩ := Wheel.surj_frame hh q
  rcases ha _ ((Wheel.frame_zeros hh _).mp hq) with he|he
  · left;rw [he,act_zero,add_zero]
  right;rw [he,hp]

theorem Base.access.prepend (h : Base.access g) (hj : JoinedIn U f g) : Base.access f := by
  obtain ⟨P,h,hd,hf,hc⟩ := h
  exact ⟨P,h,hd,hf,hc.prepend hj⟩

theorem Range.positive (hc : Range c) (hy : 0<u.2) (h : Pushes A u f (coefficients c.field))
    (hA : 0<determinant A) (hf : f∈U) (hs : Sole f) (ho : occupied f 0)
    (hl : leadingTag f=0) (ht : 0<tr f 0) :
    ∃ P : Base, ∃ t∈Ioo 0 (P.stop 0), P.Valid ∧ JoinedIn U f (P.F 0 t) ∧ sizes f 0=sizes (P.F 0 t) 0 := by
  have hi : ¬badInfinity f := fun h => (regular_iff _).mp hf (.inr (.inl h))
  obtain ⟨r,hr,hp⟩ := hc.view hy h hs ho hi hl
  have ha := hp.eigenvalues 0
  rw [act_zero,add_zero] at ha
  have hv := hr.live (ht.trans_eq ha.1.symm) (by rw [ha.1,ha.2];exact (occupied_focus ho).2)
  have hj := hp.joined hA hf
  have hj := hj.trans (joined_scale hj.target_mem hr.frame.1)
  have hj := hj.trans (hr.strong.joined (det_inv_pos hr.frame.2.1) hj.target_mem)
  refine ⟨r.out,r.t,hv,hr.valid,hj,?_⟩
  rw [hp.sizes_eq 0,act_zero,add_zero,sizes_scale hr.frame.1.ne',hr.strong.sizes_eq 0,act_zero,add_zero]

theorem Range.covers (hc : Range c) (hy : 0<u.2) (h : Pushes A u f (coefficients c.field))
    (hA : 0<determinant A) (hf : f∈U) (hs : Sole f) (hl : leadingTag f=0)
    (ht : 0<tr f 0) (ho : (sizes f 0).2=2) : Base.access f := by
  obtain ⟨P,t,hv,hr,hj,he⟩ := hc.positive hy h hA hf hs (occupied_iff.mpr (by rw [ho];norm_num)) hl ht
  exact (hr.coverage hv hj.target_mem (by rw [←he];exact ho)).prepend hj

theorem Sector.covers (h : Sector f) (hf : f∈U) (hs : Sole f) (ht : 0<tr f 0)
    (ho : (sizes f 0).2=2) : Base.access f := by
  obtain ⟨_,u,c,hA,hp,hc,hy⟩ := h.witness
  exact hc.covers hy hp hA hf hs h.infty.2.2 ht ho

end Chambers.Sct
