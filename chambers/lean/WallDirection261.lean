import WallSide261
open Set
noncomputable section
namespace Chambers.Wall
open Chambers.Affine
variable {f : Coeff} {x y z v : Plane}

theorem along (f : Coeff) (x v : Plane) (t : ℝ) :
    vel f (x+t • v) = vel f x + t • (act (jac f x) v + t • hom f v 0) := by
  ext <;> simp [vel,hom,act,jac] <;> ring

theorem parallel_root (hv : v ≠ 0) (hx : vel f x = 0) (hy : vel f y = 0) (hn : y ≠ x)
    (he : wedge v (y-x) = 0) :
    ∃ t : ℝ, y = x+t • v ∧ act (jac f x) v + t • hom f v 0 = 0 := by
  obtain ⟨t,ht⟩ := Sector.parallel hv he
  have ha : y = x+t • v := by rw [←ht]; abel
  have hb : t ≠ 0 := by intro h; rw [h,zero_smul,add_zero] at ha; exact hn ha
  rw [ha,along,hx,zero_add] at hy
  exact ⟨t,ha,(smul_eq_zero.mp hy).resolve_left hb⟩

theorem one_off (hv : v ≠ 0) (hi : LeadingRegular f) (hx : vel f x = 0)
    (hy : vel f y = 0) (hz : vel f z = 0) (hn : y ≠ x) (hn' : z ≠ x) (hne : y ≠ z) :
    wedge v (y-x) ≠ 0 ∨ wedge v (z-x) ≠ 0 := by
  by_contra! he
  obtain ⟨t,ht,ha⟩ := parallel_root hv hx hy hn he.1
  obtain ⟨s,hs,hb⟩ := parallel_root hv hx hz hn' he.2
  have h : (t-s) • hom f v 0 = 0 := by
    rw [sub_smul,add_left_cancel (ha.trans hb.symm),sub_self]
  have ht' := sub_eq_zero.mp ((smul_eq_zero.mp h).resolve_right (hi v hv))
  exact hne (by rw [ht,hs,ht'])

theorem transverse (hv : v ≠ 0) (ha : ang f v = 0) (he : wedge v (act (jac f x) v) = 0)
    (h : vel f 0 = 0) (hx : vel f x = 0) (hy : vel f y = 0)
    (h₁ : wedge v x ≠ 0) (h₂ : wedge v y ≠ 0) (h₃ : wedge v (y-x) ≠ 0) :
    wedge v (act (jac f 0) y) = 0 := by
  let t := wedge v x / wedge v y
  have hty : t * wedge v y = wedge v x := div_mul_cancel₀ _ h₂
  have ht : t ≠ 0 := div_ne_zero h₁ h₂
  have ht' : 1-t ≠ 0 := by
    intro hn
    rw [←sub_eq_zero.mp hn,one_mul] at hty
    apply h₃
    simp only [wedge,Prod.fst_sub,Prod.snd_sub] at *
    linarith
  have hr : wedge v (t • y-x) = 0 := by
    simp only [wedge,Prod.fst_sub,Prod.snd_sub,Prod.smul_fst,Prod.smul_snd,smul_eq_mul] at *
    linarith
  obtain ⟨k,hk⟩ := Sector.parallel hv hr
  have hs : wedge v (vel f (t • y)) = 0 := by
    have hk' : t • y = x+k • v := by rw [←hk]; abel
    rw [hk',along,hx,zero_add]
    simp only [wedge,ang,Prod.fst_add,Prod.snd_add,Prod.smul_fst,Prod.smul_snd,smul_eq_mul] at *
    linear_combination k*he + k^2*ha
  have hy' : hom f y 0 = -act (jac f 0) y := by
    have hh := Sector.secant h hy
    rw [sub_zero] at hh
    rw [hh,neg_neg]
  have hh : vel f (t • y) = (t*(1-t)) • act (jac f 0) y := by
    rw [←zero_add (t • y),along,h,hy']
    module
  have hp : t*(1-t)*wedge v (act (jac f 0) y) = 0 := by
    rw [hh] at hs
    simp only [wedge,Prod.smul_fst,Prod.smul_snd,smul_eq_mul] at *
    linear_combination hs
  exact (mul_eq_zero.mp hp).resolve_left (mul_ne_zero ht ht')

theorem rotation_ne (hc : CW f 0) (ho : occupied f 0) (hi : LeadingRegular f)
    (h₀ : 0 ∈ Zeros.sources f) (hx : x ∈ Zeros.sources f) (hn : x ≠ 0)
    (hy : y ∈ Zeros.saddles f) (hz : z ∈ Zeros.saddles f) (hne : y ≠ z)
    (ha : ang f v = 0) (hp : 0 < Sector.pole f v) :
    wedge v (act (jac f x) v) ≠ 0 := by
  have hv : v ≠ 0 := by intro he; simp [he,Sector.pole,turn] at hp
  have off (w : Plane) (hw : vel f w = 0) (hn : w ≠ 0) : wedge v w ≠ 0 := by
    simpa only [sub_zero] using Sector.off h₀.1 hc hw hn hv ha
  intro he
  have no (a b) (hi : a ∈ Zeros.saddles f) (hj : b ∈ Zeros.saddles f)
      (hn' : a ≠ b) (hw : wedge v (a-x) ≠ 0) : False := by
    have hn'' := neq hi h₀
    have hr := transverse hv ha he h₀.1 hx.1 hi.1 (off _ hx.1 hn) (off _ hi.1 hn'') hw
    obtain ⟨t,ht⟩ := Sector.parallel hv hr
    have hu : act (jac f 0) a ≠ 0 := by
      intro hh
      have hh' := hc a hn''
      simp [hh,wedge] at hh'
    have ht' : t ≠ 0 := by intro e; rw [ht,e,zero_smul] at hu; exact hu rfl
    have hg : ang f (act (jac f 0) a) = 0 := by rw [ht,Sector.scale_a,ha,mul_zero]
    have hp' : 0 < Sector.pole f (act (jac f 0) a) := by
      rw [ht,Sector.scale_p]; exact mul_pos (by positivity) hp
    obtain ⟨M,p,h,ha',hv'⟩ := secant_form hc hn'' h₀.1 hi.1 hg
    have hs := h.positive_ratio hu hg hp'
    rw [hv'] at hs
    have hn₁ : act M x ≠ 0 := h.act_ne hn
    have hn₂ : act M b ≠ (1,0) := ha' ▸ (inject h).ne hn'.symm
    exact (line_blocked (act_zero M ▸ source_push h h₀) (ha' ▸ saddle_push h hi)
      (source_push h hx) (saddle_push h hj) hn₁ hn₂ hs).vacant (occupied_push h ho)
  rcases one_off hv hi hx.1 hy.1 hz.1 (neq hy hx) (neq hz hx) hne with hd|hd
  · exact no y z hy hz hne hd
  exact no z y hz hy hne.symm hd

end Chambers.Wall
