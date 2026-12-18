import WheelRobust261
import WheelObstruction261

/-! A variable radial perturbation keeps the angular velocity
unchanged. A nested pair of radial barriers therefore still
forces two orbits, even if the outer barrier meets a saddle. -/
open Set Filter
open scoped Topology
noncomputable section
namespace Chambers.Wheel
open Chambers.Affine
variable {f g : Coeff} {K H : Set Plane} {v : Plane} {d : ℝ}

def slope (v p : Plane) := v.1*p.1+v.2*p.2
def tilt (f : Coeff) (v : Plane) : Coeff :=
  ![f 0,f 1,f 2,f 3+v.1,f 4+v.2,f 5,f 6,f 7,f 8,f 9,f 10+v.1,f 11+v.2]

theorem tilt_base (f : Coeff) : tilt f 0=f := by ext i;fin_cases i <;> simp [tilt]
theorem tilt_cont (f : Coeff) : Continuous (tilt f) := by
  apply continuous_pi
  intro i;fin_cases i <;> simp [tilt] <;> fun_prop
theorem tilt_vel (f : Coeff) (v p : Plane) : vel (tilt f v) p=vel f p+slope v p • p := by
  ext <;> simp [tilt,vel,hom,slope] <;> ring
theorem tilt_spin (f : Coeff) (v p : Plane) : spin (tilt f v) p=spin f p := by
  simp [spin,tilt_vel,wedge];ring
theorem tilt_trace (f : Coeff) (v : Plane) : tr (tilt f v) 0=tr f 0 := by simp [tr,tilt]

theorem Rotor.tilted (h : Rotor f) (v : Plane) : Rotor (tilt f v) := by
  refine ⟨by simp [tilt_vel,h.base],?_⟩
  intro p hp
  rw [show initial (tilt f v) p=initial f p by simp [initial,jac,tilt]]
  exact h.rot p hp

def Out (g f : Coeff) (K : Set Plane) :=
  ∀ p ∈ closure (inner K), ∃ r > (0:ℝ), vel g p=vel f p+r • p

theorem Out.exits (h : Out g f K) (hf : Guard f K) : Exits g f K := by
  intro p hp
  obtain ⟨r,hr,he⟩ := h _ (Guard.rim_closure hp)
  rcases hf.moving hp with hs|hs
  · left;rw [he,show wedge (vel f p+r • p) (vel f p)=r*spin f p by simp [wedge,spin];ring]
    exact mul_pos hr hs
  exact .inr ⟨hs,r,hr,by rw [he,hs,zero_add]⟩

theorem Out.push (h : Out g f K) (hf : Guard f K) : RadialPush g K := by
  intro p hp hn s he
  obtain ⟨r,hr,hh⟩ := h _ hp
  have hv : spin f p=0 := by
    have hw : spin f p=wedge p (vel f p+r • p) := by simp [wedge,spin];ring
    rw [hw,←hh,he,wedge_scale₂,wedge_fixed,mul_zero]
  rcases hf.closure_cases hp with ha|ha
  · exact ((hf.positive ha hn).ne' hv).elim
  rw [(hf.moving ha).resolve_left (not_lt.mpr hv.le),zero_add] at hh
  exact (smul_left_injective ℝ hn (hh.symm.trans he)) ▸ hr

theorem Out.enters (h : Out g f K) (hf : Guard g K) (hh : RegularRim g K) : Enters f g K := by
  intro p hp
  obtain ⟨r,hr,he⟩ := h _ (Guard.rim_closure hp)
  have ha := hh.strict hf (Guard.rim_closure hp) (hf.nonzero hp.1)
  rw [show wedge (vel g p) (vel f p)=r*spin g p by simp [he,spin,wedge];ring]
  exact mul_pos hr ha

theorem Out.pull (h : Out g f K) (hg : Guard g K) (hh : RegularRim g K) : RadialPull f K := by
  intro p hp hn s he
  obtain ⟨r,_,hv⟩ := h _ hp
  have ha := hh.strict hg hp hn
  rw [spin,hv,he,←add_smul,wedge_scale₂,wedge_fixed,mul_zero] at ha
  exact (lt_irrefl _ ha).elim

theorem tilt_bound (hd : 0<d) (h : IsCompact K) :
    ∀ᶠ v in 𝓝 (0:Plane), ∀ p ∈ K, |slope v p|<d := by
  apply h.eventually_forall_of_forall_eventually
  intro p hp
  have hc : Continuous (fun w : Plane × Plane => |slope w.1 w.2|) := by unfold slope;fun_prop
  exact (hc.continuousAt (x:=(0,p))).eventually_lt_const (by simpa [slope] using hd)

theorem two_tilt (hf : Guard f K) (hd : 0<d) (hg : Guard (bias f (2*d)) H)
    (hh : RegularRim (bias f (2*d)) H) (hs : H ⊆ inner K)
    (ht : 0<tr (bias f d) 0) (hv : 0<det (bias f d) 0)
    (hl : LeadingRegular (bias f d)) (hsi : SimpleZeros (bias f d)) :
    ∀ᶠ v in 𝓝 (0:Plane), ¬noPair (tilt (bias f d) v) := by
  have he : Tendsto (tilt (bias f d)) (𝓝 (0:Plane)) (𝓝 (bias f d)) := by
    simpa only [tilt_base] using (tilt_cont (bias f d)).tendsto 0
  filter_upwards [tilt_bound hd hf.compact_inner,tilt_bound hd hg.compact_inner,
    he.eventually (nearby hl hsi hv)] with v h₁ h₂ h₃ hn
  let k := tilt (bias f d) v
  have ho : Out k f K := by
    intro p hp
    refine ⟨d+slope v p,by linarith only [(abs_lt.mp (h₁ p hp)).1],?_⟩
    rw [show k=tilt (bias f d) v from rfl,tilt_vel,bias_vel,add_smul,add_assoc]
  have hi : Out (bias f (2*d)) k H := by
    intro p hp
    refine ⟨d-slope v p,sub_pos.mpr (abs_lt.mp (h₂ p hp)).2,?_⟩
    rw [show k=tilt (bias f d) v from rfl,tilt_vel,bias_vel,bias_vel]
    module
  have hr := (hf.toRotor.biased d).tilted v
  have he := hi.enters hg hh
  obtain ⟨G,hG,hG',ha⟩ := hg.pull_orbit hr he (hi.pull hg hh) ((tilt_trace _ _).symm ▸ ht) h₃.2 h₃.1
  obtain ⟨r,_,hp⟩ := hg.point (show ((1,0):Plane)≠0 by simp)
  have hx : 0 < spin k (r • (1,0)) := by
    rw [show k=tilt (bias f d) v from rfl,tilt_spin,bias_spin]
    exact hf.positive (hs hp.1) (hg.nonzero hp.1)
  obtain ⟨J,hJ,hJ',hb⟩ := hf.push_orbit hr hg (ho.exits hf) (ho.push hf) he h₃.1
    (hs hp.1) (fun h => inner_ne h hp.1) hx
  have hq := hn ⟨hG,ha⟩ ⟨hJ,hb⟩
  rw [←hq] at hJ'
  obtain ⟨_,_,_,_,rfl⟩ := hG
  exact hJ' (mem_range_self 0) (hG' (mem_range_self 0))

end Chambers.Wheel
