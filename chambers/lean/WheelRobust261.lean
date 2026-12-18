import WheelTurn261

/-! Robustness of the inward comparison. The zero at the
center is removed by dividing the velocity by the radius
along each chord, before applying compactness. -/
open Set Filter Function
open scoped Topology
noncomputable section
namespace Chambers.Wheel
open Chambers.Affine
variable {f g : Coeff} {K : Set Plane} {p : Plane} {t : ℝ}

theorem Guard.chord (h : Guard f K) (hp : p ∈ closure (inner K)) (hn : p ≠ 0) :
    ∃ v ∈ rim K, ∃ s ∈ Ioc (0:ℝ) 1, p=s • v := by
  rcases h.closure_cases hp with hp|hp
  · obtain ⟨r,hr,hh⟩ := h.point hn
    have he : 1 < r := lt_of_not_ge fun he => hp r ⟨hr.le,he⟩ hh.1
    exact ⟨_,hh,r⁻¹,⟨inv_pos.mpr hr,(inv_lt_one_of_one_lt₀ he).le⟩,(inv_smul_smul₀ hr.ne' p).symm⟩
  exact ⟨_,hp,1,⟨one_pos,le_rfl⟩,(one_smul ℝ p).symm⟩

def rayRate (f : Coeff) (p : Plane) (t : ℝ) := act (jac f 0) p+t • hom f p 0

theorem velocity_rate (h : vel f 0=0) (p : Plane) (t : ℝ) :
    vel f (t • p)=t • rayRate f p t := by
  have h₀ := congrArg Prod.fst h
  have h₁ := congrArg Prod.snd h
  simp [vel,hom] at h₀ h₁
  ext <;> simp [rayRate,act,jac,vel,hom,h₀,h₁] <;> ring

theorem Enters.near (h : Enters g f K) (hf : Guard f K) :
    ∀ᶠ G in 𝓝 g, Enters G f K := by
  apply hf.compact_rim.eventually_forall_of_forall_eventually
  intro p hp
  have hc : Continuous (fun v : Coeff × Plane => wedge (vel f v.2) (vel v.1 v.2)) := by
    unfold wedge vel hom;fun_prop
  exact hc.continuousAt.eventually_const_lt (h p hp)

def inwardRay (g : Coeff) (p : Plane) (s : ℝ) :=
  wedge p (rayRate g p s) ≠ 0 ∨ ratio p (rayRate g p s)<0

theorem RadialPull.ray (h : RadialPull g K) (hf : Guard f K) (hr : Rotor g) (hp : p ∈ rim K)
    (ht : t ∈ Icc 0 1) : inwardRay g p t := by
  have hn := hf.nonzero hp.1
  rcases ht.1.eq_or_lt with rfl|hs
  · left; simpa [rayRate,initial] using (hr.rot _ hn).ne'
  by_cases he : wedge p (rayRate g p t)=0
  swap; exact .inl he
  right
  have hh : t • p ∈ closure (inner K) := by
    rcases ht.2.eq_or_lt with rfl|ht
    · simpa using Guard.rim_closure hp
    exact subset_closure (rim_inner hp ⟨hs.le,ht⟩)
  apply h _ hh (smul_ne_zero hs.ne' hn)
  rw [velocity_rate hr.base,smul_comm]
  exact congrArg (t • ·) (ratio_eq hn he)

theorem RadialPull.near (h : RadialPull g K) (hf : Guard f K) (hr : Rotor g) :
    ∀ᶠ G in 𝓝 g, vel G 0=0 → RadialPull G K := by
  have he : ∀ᶠ G in 𝓝 g, ∀ p ∈ rim K ×ˢ Icc (0:ℝ) 1, inwardRay G p.1 p.2 := by
    apply (hf.compact_rim.prod isCompact_Icc).eventually_forall_of_forall_eventually
    rintro ⟨p,t⟩ ⟨hp,ht⟩
    have hc : Continuous (fun w : Coeff × Plane × ℝ => rayRate w.1 w.2.1 w.2.2) := by
      unfold rayRate act jac hom;fun_prop
    have hv : Continuous (fun w : Coeff × Plane × ℝ => w.2.1) := continuous_snd.fst
    rcases h.ray hf hr hp ht with ha|ha
    · have h₁ : Continuous (fun w : Coeff × Plane × ℝ => wedge w.2.1 (rayRate w.1 w.2.1 w.2.2)) :=
        (hv.fst.mul hc.snd).sub (hv.snd.mul hc.fst)
      exact ((h₁.continuousAt (x:=(g,p,t))).eventually_ne ha).mono fun _ h => .inl h
    have h₂ := (ratio_cont (w:=rayRate g p t) (hf.nonzero hp.1)).comp (f:=fun w : Coeff × Plane × ℝ => (w.2.1,rayRate w.1 w.2.1 w.2.2)) (x:=(g,p,t))
      ((hv.prodMk hc).continuousAt (x:=(g,p,t)))
    exact (h₂.eventually_lt continuousAt_const ha).mono fun _ h => .inr h
  filter_upwards [he] with G he hG q hq hn r hv
  obtain ⟨p,hp,t,ht,rfl⟩ := hf.chord hq hn
  have hx := he (p,t) ⟨hp,ht.1.le,ht.2⟩
  rw [velocity_rate hG,smul_comm r t] at hv
  have hv' : rayRate G p t=r • p := smul_right_injective Plane ht.1.ne' hv
  change wedge p (rayRate G p t) ≠ 0 ∨ ratio p (rayRate G p t)<0 at hx
  rw [hv',ratio_scale (hf.nonzero hp.1),wedge_scale₂,wedge_fixed,mul_zero] at hx
  exact hx.resolve_left fun hh => hh rfl

theorem Turns.near (h : Turns f g) (hf : Guard f K) (he : RegularRim f K) (hr : Rotor g) :
    ∀ᶠ G in 𝓝 g, vel G 0=0 → Enters G f K ∧ RadialPull G K := by
  filter_upwards [(h.enters he).near hf,(h.pull hf he).near hf hr] with G he hp hG
  exact ⟨he,hp hG⟩

end Chambers.Wheel
