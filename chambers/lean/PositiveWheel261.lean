import PositiveFence261

/-! A lone simple repeller in the invariant upper half-plane forces
    a periodic image. Vanishing of the tangency polynomial at a
    positive slope would give another equilibrium or zero determinant. -/
open Set
noncomputable section
namespace Chambers.Fence
open Chambers.Affine
open Chambers.Offset (Raw)
variable {p : Raw} {m : Plane}

structure Lone (p : Raw) (m : Plane) : Prop extends Oval p where
  high : 0<m.2
  zero : vel p.make m=0
  det : 0<Chambers.det p.make m
  trace : 0≤tr p.make m
  sole : ∀ q, 0≤q.2 → vel p.make q=0 → q=m

namespace Lone
variable (h : Lone p m)
include h
theorem west : m.1<0 := by
  have h' := congrArg Prod.snd h.zero
  simp [vel,hom,Raw.make] at h'
  exact neg_of_mul_neg_left (show m.1*m.2 < 0 by linarith only [h',h.offset]) h.high.le

omit h in
theorem speed (t : ℝ) : tilt p m t=(m.1+m.2*t)*lead p t-t*curl p m t := by
  unfold curl lead tilt;ring

omit h in
theorem characteristic (t : ℝ) : m.2*curl p m t=
    (m.1+m.2*t)^2-tr p.make m*(m.1+m.2*t)+Chambers.det p.make m := by
  simp [curl,tr,Chambers.det,Raw.make];ring

theorem nozero (t : ℝ) (ht : 0<t) : tilt p m t≠0 := by
  intro he
  let y := -m.1/t-m.2
  have hy : (m.2+y)*t+m.1=0 := by unfold y;field_simp;ring
  have ha : 0<m.2+y := by unfold y;linarith only [div_pos (neg_pos.mpr h.west) ht]
  have hc : curl p m t + y*lead p t=0 := by
    rw [speed] at he
    apply (mul_eq_zero.mp ?_).resolve_left ht.ne'
    linear_combination (lead p t)*hy-he
  have h₁ := congrArg Prod.fst h.zero
  have h₂ := congrArg Prod.snd h.zero
  have h₃ : vel p.make (m+(y*t,y))=0 := by
    unfold curl lead at hc
    simp [vel,hom,Raw.make] at h₁ h₂
    apply Prod.ext
    · simp [vel,hom,Raw.make]
      linear_combination h₁+y*t*hy-y*hc
    simp [vel,hom,Raw.make]
    linear_combination h₂+y*hy
  have he' := congrArg Prod.snd (h.sole _ ha.le h₃)
  have he'' : y=0 := by simpa using he'
  rw [he'',zero_mul,add_zero] at hc
  have ht' : m.1+m.2*t=0 := by rw [he'',add_zero] at hy;linarith only [hy]
  have hh := characteristic (p:=p) (m:=m) t
  simp [ht',hc] at hh
  exact h.det.ne hh

theorem neg (t : ℝ) (ht : 0<t) : tilt p m t<0 := by
  have hz : tilt p m 0<0 := by
    simpa [tilt] using neg_neg_of_pos (mul_pos_of_neg_of_neg h.west h.toOval.cp)
  by_contra! hh
  have hc : Continuous (tilt p m) := by unfold tilt;fun_prop
  obtain ⟨s,hs,he⟩ := intermediate_value_Icc ht.le hc.continuousOn ⟨hz.le,hh⟩
  exact h.nozero s (hs.1.lt_of_ne (fun e => hz.ne (e.symm ▸ he))) he

theorem rot (t : ℝ) : 0<curl p m t := by
  rcases le_or_gt (m.1+m.2*t) 0 with hs|hs
  · apply pos_of_mul_pos_right _ h.high.le
    rw [characteristic]
    exact add_pos_of_nonneg_of_pos (sub_nonneg.mpr
      ((mul_nonpos_of_nonneg_of_nonpos h.trace hs).trans (sq_nonneg _))) h.det
  have ht : 0<t := pos_of_mul_pos_right (by linarith only [h.west,hs]) h.high.le
  have hi := h.neg t ht
  rw [speed] at hi
  exact pos_of_mul_pos_right ((mul_pos hs (h.toOval.positive t)).trans (sub_neg.mp hi)) ht.le

theorem rota (v : Plane) (hv : v ≠ 0) : 0 < wedge v (act (jac p.make m) v) := by
  rcases eq_or_ne v.2 0 with ht|ht
  · have hx : v.1 ≠ 0 := fun he => hv (Prod.ext he ht)
    have hr : wedge v (act (jac p.make m) v) = m.2*v.1^2 := by
      simp [wedge,act,jac,Raw.make,ht]; ring
    rw [hr]
    exact mul_pos h.high (sq_pos_of_ne_zero hx)
  have he : wedge v (act (jac p.make m) v) = v.2^2 * curl p m (v.1/v.2) := by
    simp [wedge,act,jac,Raw.make,curl]; field_simp; ring
  rw [he]
  exact mul_pos (sq_pos_of_ne_zero ht) (h.rot _)

theorem stop (v : Plane) (hv : v ≠ 0) (hp : 0 < m.2+v.2) 
    (a : ℝ) (ha : vel p.make (m+v) = a • v) : a < 0 := by
  have h₁ := congrArg Prod.fst h.zero
  have h₂ := congrArg Prod.snd h.zero
  simp [vel,hom,Raw.make] at h₁ h₂
  have hn : v.2 ≠ 0 := by
    intro ht
    have he := congrArg Prod.snd ha
    simp [vel,hom,Raw.make,ht] at he
    have hh : m.2 * v.1 = 0 := by linarith only [he,h₂]
    exact hv (Prod.ext ((mul_eq_zero.mp hh).resolve_left h.high.ne') ht)
  let y := v.2
  let t := v.1/v.2
  have he : v = (y*t,y) := by ext <;> simp [t,y,hn,mul_div_cancel₀]
  rw [he] at ha
  have hx := congrArg Prod.fst ha
  have hy := congrArg Prod.snd ha
  simp [vel,hom,Raw.make] at hx hy
  let T := p.q*t^2+p.B*t+p.C
  let L := (2*p.q*m.1+p.B*m.2+p.d)*t+p.B*m.1+2*p.C*m.2+p.e
  have h₃ : L+y*T = a*t := by
    apply mul_left_cancel₀ (show y ≠ 0 from hn)
    unfold L T
    linear_combination hx-h₁
  have h₄ : (m.2+y)*t+m.1 = a := by
    apply mul_left_cancel₀ (show y ≠ 0 from hn)
    linear_combination hy-h₂
  have hd := h.toOval.positive t
  by_contra! hu
  have ht : 0 < t := by
    apply pos_of_mul_pos_right _ hp.le
    change 0 < (m.2+y)*t
    linarith only [hu,h₄,h.west]
  have hv : tilt p m t = a*lead p t := by
    unfold tilt lead
    unfold L T at h₃
    linear_combination t*h₃-(p.q*t^2+p.B*t+p.C)*h₄
  exact (h.neg t ht).not_ge (hv.symm ▸ mul_nonneg hu hd.le)

theorem loop (ht : 0<tr p.make m) (hf : (zeros p.make).Finite) :
    ∃ G : Set Plane, (field p.make).PeriodicOrbit G ∧ FourCycles.Surrounds G m := by
  obtain ⟨r,hr,hr',_,hv⟩ := h.toOval.ready h.high
  subst p
  have H : Model r m := ⟨hr',h.high,h.zero,h.det,ht,hv,h.rota,fun v hn hu _ => h.stop v hn hu,h.sole⟩
  obtain ⟨G,hG,hs⟩ := H.loop hf
  obtain ⟨u,⟨he,_⟩,hu,_⟩ := FourCycles.periodic_orbit_mark hG
  rw [field_eval] at he
  obtain ⟨z,hz,hn,⟨T,hT,hper⟩,e⟩ := hG
  let L : FourCycles.Loop (field r.p.make) := ⟨z,hz,hn,T,hT,hper⟩
  obtain ⟨s,hs'⟩ := (FourCycles.Perko.Chart.frame.surrounds_level
    (show FourCycles.Surrounds (range L.z) u from e.symm ▸ hu)).1
  simp only [FourCycles.Perko.Chart.height] at hs'
  have he' := h.sole u ((hs _ (e ▸ mem_range_self s)).trans hs'.le) he
  exact ⟨G,⟨z,hz,hn,⟨T,hT,hper⟩,e⟩,he' ▸ hu⟩

end Lone
end Chambers.Fence
