import StressCap261
/-! Clip the denominator off the support cone. On the
guard itself the unmodified coordinate formula applies. -/
open Set Filter
open scoped Topology
noncomputable section
namespace Chambers.Fence.Crowd.Stress.Step
open Chambers.Affine Wheel
variable (s : Step)
def clip (a : ℝ) (z : Plane) :=
  Real.sqrt (1-2*s.t*(s.v.m z/max (s.l z) (a*(1+‖z‖))))
def bend (a : ℝ) (z : Plane) : Plane := (z.1,z.2*s.clip a z)
theorem bend0 (a : ℝ) : s.bend a 0=0 := by simp [bend]
theorem bend_cont {a : ℝ} (h : 0<a) : Continuous (s.bend a) := by
  have hn : ∀z : Plane,max (s.l z) (a*(1+‖z‖))≠0 := fun z=>
    ((show 0<a*(1+‖z‖) by positivity).trans_le (le_max_right ..)).ne'
  have hc : Continuous s.l := by unfold l;fun_prop
  unfold bend clip Diff.m;fun_prop (disch:=assumption)

def profile (z : Plane) : Cap := (‖z‖⁻¹ • z,‖z‖/(1+‖z‖))
variable {z : Plane}
theorem profile_ok (hz : z≠0) : profile z∈profiles := by
  have hr := norm_pos_iff.mpr hz
  refine ⟨?_,(div_nonneg hr.le (by positivity)),(div_le_one (by positivity)).mpr (by linarith)⟩
  simp [profile,Metric.mem_sphere,dist_zero_right,norm_smul,hr.ne']
theorem prof_L (hz : z≠0) : s.L (profile z)=s.l z/(1+‖z‖) := by
  have hr:=norm_pos_iff.mpr hz
  simp [L,l,profile];field_simp;ring
theorem prof_U (hz : z≠0) : s.U (profile z)=s.u z/(1+‖z‖) := by
  have hr:=norm_pos_iff.mpr hz
  simp [U,u,profile];field_simp;ring
theorem prof_m (hz : z≠0) : (profile z).2*s.v.m (profile z).1=s.v.m z/(1+‖z‖) := by
  have hr:=norm_pos_iff.mpr hz
  simp [Diff.m,profile];field_simp
theorem prof_Q (hz : z≠0) : s.Q (profile z)=s.q z/((1+‖z‖)*‖z‖) := by
  have hr:=norm_pos_iff.mpr hz
  simp [Q,q,profile];field_simp;ring
theorem prof_st (hz : z≠0) (a : ℝ) : s.stretch a (profile z)=s.clip a z := by
  have hr : 0<1+‖z‖ := by positivity
  unfold stretch clip
  rw [s.prof_m hz,s.prof_L hz,show max (s.l z/(1+‖z‖)) a = max (s.l z) (a*(1+‖z‖))/(1+‖z‖) by
    rw [←max_div_div_right hr.le,mul_div_cancel_right₀ _ hr.ne']]
  rw [div_div_div_cancel_right₀ hr.ne']
theorem prof_x (hz : z≠0) : xcut (profile z)=(1-z.1)/(1+‖z‖) := by
  have hr:=norm_pos_iff.mpr hz
  simp [xcut,profile];field_simp;ring
theorem prof_y (hz : z≠0) (a : ℝ) :
    ycut s.P.r (s.stretch a (profile z)) (profile z)=(1-xi s.P.r (s.bend a z))/(1+‖z‖) := by
  have hr:=norm_pos_iff.mpr hz
  rw [ycut,s.prof_st hz,prof_x hz]
  simp [xi,bend,profile];field_simp;ring
theorem scaled (n j e r u q t : ℝ) (p : Plane) :
    s.stress (t • p) n j e r u (t*q)=t^2*s.stress p n j e r u q := by
  simp [stress,core,tail,Diff.m];ring
theorem prof_value (hz : z≠0) (hl : s.l z≠0) : s.value (profile z)=‖z‖⁻¹^2*s.out z := by
  have hr:=norm_pos_iff.mpr hz
  have hn : 1+‖z‖≠0 := by positivity
  have he : s.e (profile z)=s.E z := by
    rw [e,s.prof_m hz,s.prof_L hz,E,div_div_div_cancel_right₀ hn]
  have h₁ : s.n (profile z)=s.N z := by rw [n,he,N]
  have h₂ : s.J (profile z)=s.j z := by rw [J,h₁,j]
  have h₃ : (profile z).2*(profile z).1.2/s.L (profile z)=z.2/s.l z := by
    rw [s.prof_L hz];simp [profile];field_simp
  have h₄ : s.Q (profile z)/s.L (profile z)=‖z‖⁻¹*(s.q z/s.l z) := by
    rw [s.prof_Q hz,s.prof_L hz];field_simp
  rw [value,h₁,h₂,he,h₃,h₄,s.prof_U hz,s.prof_L hz,div_div_div_cancel_right₀ hn,profile,out]
  exact s.scaled ..

variable {s} {a : ℝ}
theorem useful.high (h : s.useful a) (z : Plane) : 1/2<s.clip a z := by
  by_cases hz : z=0
  · norm_num [clip,hz,Diff.m]
  rw [←s.prof_st hz];exact (h _ (profile_ok hz)).1

def hot (s : Step) (a : ℝ) (z : Plane) :=
  a*(1+‖z‖)<s.l z ∧ 0<s.N z ∧ 0<s.u z ∧ (z≠0 → 0<s.out z)
theorem useful.active (h : s.useful a) (ha : 0<a) (hb : a<1)
    (hx : z.1≤1) (hy : xi s.P.r (s.bend a z)≤1) : s.hot a z := by
  by_cases hz : z=0
  · simp [hot,hz,l,N,E,Diff.m,u,hb]
  have ht:=norm_pos_iff.mpr hz
  have hr : 0<1+‖z‖ := by positivity
  obtain ⟨hl,hu,hv⟩ := (h _ (profile_ok hz)).2
    (by rw [prof_x hz];exact div_nonneg (sub_nonneg.mpr hx) hr.le)
    (by rw [s.prof_y hz];exact div_nonneg (sub_nonneg.mpr hy) hr.le)
  rw [s.prof_L hz,lt_div_iff₀ hr] at hl
  rw [s.prof_U hz,div_pos_iff_of_pos_right hr] at hu
  rw [s.prof_value hz ((mul_pos ha hr).trans hl).ne'] at hv
  have hm : s.clip a z=s.N z := by rw [clip,max_eq_left hl.le];rfl
  exact ⟨hl,hm ▸ (by linarith only [h.high z]),hu,fun _=>pos_of_mul_pos_right hv (sq_nonneg _)⟩
theorem hot.pos (h : s.hot a z) (ha : 0<a) : 0<s.l z :=
  (show 0<a*(1+‖z‖) by positivity).trans h.1
theorem hot.agrees (h : s.hot a z) : s.bend a =ᶠ[𝓝 z] s.move := by
  have hc : Continuous s.l := by unfold l;fun_prop
  have ht : Continuous (fun p : Plane=>a*(1+‖p‖)) := by fun_prop
  filter_upwards [ht.continuousAt.eventually_lt hc.continuousAt h.1] with p hp
  rw [bend,clip,max_eq_left hp.le];rfl

theorem useful.proper {K : Set Plane} (h : s.useful a) (ha : 0<a) (hc : IsCompact K) :
    IsCompact (s.bend a ⁻¹' K) := by
  refine Metric.isCompact_iff_isClosed_bounded.mpr ⟨hc.isClosed.preimage (s.bend_cont ha),?_⟩
  obtain ⟨r,hr⟩:=(Metric.isBounded_iff_subset_closedBall (0:Plane)).mp hc.isBounded
  refine (Metric.isBounded_iff_subset_closedBall (0:Plane)).mpr ⟨2*r,?_⟩
  intro p hp
  have he:=hr hp
  have ht:=h.high p
  simp only [Metric.mem_closedBall,dist_zero_right,Prod.norm_def,bend,norm_mul,Real.norm_eq_abs,
    abs_of_pos (show 0<s.clip a p by linarith only [ht]),max_le_iff] at he ⊢
  constructor
  · linarith only [he.1,abs_nonneg p.1]
  linarith only [he.2,mul_le_mul_of_nonneg_left ht.le (abs_nonneg p.2)]

end Chambers.Fence.Crowd.Stress.Step
