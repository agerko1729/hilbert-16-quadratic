import WheelRadial261
import EllipticOpen261
import WeakRows261

/-! Generic return charts can be reached using only
perturbations radial about the marked equilibrium. -/
open Set Filter
open scoped Topology
noncomputable section
namespace Chambers.Node.Elliptic
open Chambers.Affine
open Chambers.Wheel (tilt tilt_base tilt_cont)
variable {f g : Coeff} {A : Matrix2}

def trans (A : Matrix2) (v : Plane) := (Wheel.slope v A.1,Wheel.slope v A.2)

theorem pair_tilt (f : Coeff) (v : Plane) (z : Space) :
    pairH (tilt f v) z=pairH f z+Wheel.slope v z.1 • z.1 := by
  ext <;> simp [tilt,pairH,hom,Wheel.slope] <;> ring

theorem push_tilt (h : Pushes A 0 f g) (v : Plane) :
    Pushes A 0 (tilt f (trans A v)) (tilt g v) := by
  refine ⟨h.nonsingular,fun z => ?_⟩
  rw [pair_tilt,pair_tilt,h.action,act_add,act_scale,ext_apply,smul_zero,add_zero]
  have he : Wheel.slope v (act A z.1)=Wheel.slope (trans A v) z.1 := by unfold trans act Wheel.slope;ring
  rw [he]

private theorem generic_affine (a b : ℝ) (h : b≠0) :
    ∀ᶠ t in 𝓝[>] (0:ℝ), a+b*t≠0 := by
  by_cases ha : a=0
  · filter_upwards [self_mem_nhdsWithin] with t ht
    rw [ha,zero_add];exact mul_ne_zero h (show 0<t from ht).ne'
  have hc : Continuous (fun t : ℝ => a+b*t) := by fun_prop
  exact (hc.continuousAt.eventually_ne (show a+b*0≠0 by simpa using ha)).filter_mono nhdsWithin_le_nhds

theorem horizontal_tilt (h : f 9=0) (hi : ¬badInfinity f) :
    ∃ᶠ v in 𝓝 (0:Plane), key (tilt f v)≠0 := by
  have hn : f 10-f 3 ≠ 0 := by
    intro he
    exact ((infinity_regular_iff f).mp hi).2 (by simp [delta,Binary.delta,h,he])
  let r : ℝ := if f 4=f 11 then 1 else 0
  have hk : f 4-f 11+2*r*(f 10-f 3)≠0 := by
    by_cases he : f 4=f 11
    · simpa [r,he] using hn
    simpa [r,he] using sub_ne_zero.mpr he
  let V := fun t : ℝ => (t,r*t)
  have hc : Continuous V := by unfold V;fun_prop
  have hl : Tendsto V (𝓝[>] (0:ℝ)) (𝓝 0) := by
    rw [show (0:Plane)=V 0 by ext <;> simp [V]]
    exact (hc.tendsto 0).mono_left nhdsWithin_le_nhds
  apply hl.frequently
  apply Eventually.frequently
  filter_upwards [generic_affine (f 10) 1 one_ne_zero,
    generic_affine (f 10+f 3) 2 (by norm_num),generic_affine (f 10+2*f 3) 3 (by norm_num),
    generic_affine (f 4*f 10+f 11*(f 10-2*f 3)) _ hk] with t h₁ h₂ h₃ h₄
  have he : key (tilt f (V t))=(f 10+1*t)*(f 10+f 3+2*t)*(f 10+2*f 3+3*t)*
      (f 4*f 10+f 11*(f 10-2*f 3)+(f 4-f 11+2*r*(f 10-f 3))*t) := by
    simp [tilt,V,key];ring
  rw [he];exact mul_ne_zero (mul_ne_zero (mul_ne_zero h₁ h₂) h₃) h₄

theorem tilt_horizontal (h : f 9=0) (hi : ¬badInfinity f)
    (hb : leadingTag f=0) (ha : angularTag f=1) :
    ∃ᶠ v in 𝓝 (0:Plane), Usable (tilt f v) := by
  have ht : Tendsto (tilt f) (𝓝 0) (𝓝 f) := by simpa only [tilt_base] using (tilt_cont f).tendsto 0
  have he := (good_infinity_persists hi).and
    ((Zeros.leading_persists (leading_of_good_infinity hi)).and (Hopf.angular_persists hi))
  apply ((horizontal_tilt h hi).and_eventually (ht.eventually he)).mono
  rintro v ⟨hv,hi,hl,h₁⟩
  obtain ⟨A,u,g,hd,hg,hrect,hq,hn,hk⟩ := shear_key (by simpa [tilt] using h) hv
  obtain ⟨hl',ha'⟩ := direct_tags hg hi hd
  obtain ⟨hr,hs⟩ := degree_zero hrect (fun he => hi (hg.inverse.infinity he))
    (hl'.symm.trans (hl.2.trans hb)) (ha'.symm.trans (h₁.trans ha))
  exact ⟨_,_,_,hd,hg,hrect,hr,hs,hq,hn,hk⟩

theorem tilt_dense (hi : ¬badInfinity f) (hb : leadingTag f=0) (ha : angularTag f=1) :
    ∃ᶠ v in 𝓝 (0:Plane), Usable (tilt f v) := by
  obtain ⟨p,hp,he⟩ := has_root f
  let A := rotate p
  have hd := rotate_pos hp
  have hg := change_spec A 0 f hd.ne'
  obtain ⟨hl,hu⟩ := direct_tags hg hi hd
  have hv := tilt_horizontal (rotate_spec hp he) (fun he => hi (hg.inverse.infinity he))
    (hl.symm.trans hb) (hu.symm.trans ha)
  have hc : Continuous (trans A) := by unfold trans Wheel.slope;fun_prop
  have ht : Tendsto (trans A) (𝓝 0) (𝓝 0) := by
    simpa only [show trans A 0=0 by simp [trans,Wheel.slope]] using hc.tendsto (0:Plane)
  exact ht.frequently (hv.mono (fun v hh => hh.pull (push_tilt hg v) hd))

end Chambers.Node.Elliptic
