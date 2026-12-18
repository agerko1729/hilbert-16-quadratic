import StressWedge261
/-! Uniform coordinate estimates on the whole cone of
possible guards, including points arbitrarily far away. -/
open Set Filter
open scoped Topology
noncomputable section
namespace Chambers.Fence.Crowd.Stress
open Chambers.Affine Wheel
abbrev Cap := Plane×ℝ
def profiles : Set Cap := Metric.sphere 0 1 ×ˢ Icc 0 1
theorem caps : IsCompact profiles := (isCompact_sphere ..).prod isCompact_Icc
def zeroStep (P : SecPair.Base) (d : Diff) : Step := ((P,d),0)
namespace Step
variable (s : Step)
def L (p : Cap) := 1-p.2-p.2*(s.A*p.1.1+s.b*p.1.2)
def U (p : Cap) := 1-p.2-p.2*(s.a'*p.1.1+s.b'*p.1.2)
def Q (p : Cap) := (1-p.2)*p.1.1+p.2*(-p.1.1^2+s.d'*p.1.1*p.1.2-s.u'*p.1.2^2)
def e (p : Cap) := p.2*s.v.m p.1/s.L p
def n (p : Cap) := Real.sqrt (1-2*s.t*s.e p)
def J (p : Cap) := 2/(1+s.n p)
def stretch (a : ℝ) (p : Cap) := Real.sqrt (1-2*s.t*(p.2*s.v.m p.1/max (s.L p) a))
def value (p : Cap) := s.stress p.1 (s.n p) (s.J p) (s.e p) (p.2*p.1.2/s.L p) (s.U p/s.L p) (s.Q p/s.L p)
def xcut (p : Cap) := 1-p.2-p.2*p.1.1
def ycut (r n : ℝ) (p : Cap) := xcut p+p.2*r*p.1.2*n
def strict (P : SecPair.Base) (v : Diff) :=
  ∀z:Plane,z≠0 → 0<v.C*((-P.a)*z.1^2+(P.d-P.r*P.u)*z.1*z.2-P.v*z.2^2)-
    v.m z*(P.d*z.1+Bench.bias P*z.2)
def useful (a : ℝ) := ∀p∈profiles,1/2<s.stretch a p ∧
    (0≤xcut p → 0≤ycut s.P.r (s.stretch a p) p → a<s.L p ∧ 0<s.U p ∧ 0<s.value p)

theorem move0 (P : SecPair.Base) (d : Diff) (a : ℝ) (p : Cap) : (zeroStep P d).stretch a p=1 := by
  simp [stretch,zeroStep,t]
theorem L0 (w : Lobe s.P) (hr : s.P.r≠0) (p : Cap) (hp : p∈profiles)
    (hx : 0≤xcut p) (hy : 0≤ycut s.P.r 1 p) : 0<s.L p := by
  rw [show s.L p=(1-p.2)*s.P.a+xcut p*W₀ s.P+ycut s.P.r 1 p*s.P.u by
    unfold L ycut xcut A b W₀;ring]
  have he:=sub_nonneg.mpr hp.2.2
  rcases he.eq_or_lt with hv|hv
  swap
  · exact add_pos_of_pos_of_nonneg (add_pos_of_pos_of_nonneg (mul_pos hv w.peg)
      (mul_nonneg hx w.wp.le)) (mul_nonneg hy w.up.le)
  rw [←hv,zero_mul,zero_add]
  rcases hx.eq_or_lt with hh|hh
  swap
  · exact add_pos_of_pos_of_nonneg (mul_pos hh w.wp) (mul_nonneg hy w.up.le)
  rw [←hh,zero_mul,zero_add]
  apply mul_pos (hy.lt_of_ne ?_) w.up
  have h₁ : p.2=1 := by linarith only [hv]
  have h₂ : p.1.1=0 := by simpa [xcut,h₁] using hh
  intro h₃
  have h₄ : p.1.2=0 := by simpa [ycut,xcut,h₁,h₂,hr] using h₃.symm
  have h:=hp.1
  simp [show p.1=0 from Prod.ext h₂ h₄] at h

theorem value0 {P : SecPair.Base} {v : Diff} (h : strict P v) {p : Cap} (hp : p∈profiles)
    (hs : (zeroStep P v).L p≠0) : 0<(zeroStep P v).value p := by
  have hn : p.1≠0 := by intro he;have hh:=hp.1;simp [he] at hh
  have he : (zeroStep P v).U p=(zeroStep P v).L p := by simp [U,L,zeroStep,a',b',t]
  unfold value
  rw [he,div_self hs]
  convert h _ hn using 1
  simp [stress,core,tail,J,n,A,b,a',b',d',u',Bench.bias,zeroStep,t,Step.v,Step.P];ring

theorem st_cont {a : ℝ} (ha : 0<a) : Continuous (fun z : Step×Cap=>z.1.stretch a z.2) := by
  have hh : ∀z : Step×Cap,max (z.1.L z.2) a≠0 := fun _=>(ha.trans_le (le_max_right ..)).ne'
  have hc : Continuous (fun z : Step×Cap=>z.1.L z.2) := by
    unfold L A b P SecPair.Base.a SecWeak.A SecPair.Base.u SecPair.Base.v SecPair.Base.x SecPair.Base.r;fun_prop
  unfold stretch Diff.m Diff.H Diff.W t v;fun_prop (disch:=assumption)

theorem v_cont {z : Step×Cap} (h : z.1.L z.2≠0) : ContinuousAt (fun z : Step×Cap=>z.1.value z.2) z := by
  have hk : 1+z.1.n z.2≠0 := (add_pos_of_pos_of_nonneg one_pos (Real.sqrt_nonneg _)).ne'
  unfold value stress core tail J n e L U Q a' b' d' u' Diff.m Diff.B Diff.W Diff.C Diff.H A b t v P
    SecPair.Base.d SecPair.Base.a SecWeak.A SecPair.Base.x SecPair.Base.u SecPair.Base.v SecPair.Base.r at *
  fun_prop (disch:=assumption)

theorem lower (w : Lobe s.P) (hr : s.P.r≠0) :
    ∃a>0,a<1 ∧ ∀p∈profiles,0≤xcut p → 0≤ycut s.P.r 1 p → a<s.L p := by
  have hc : ∀ᶠa in 𝓝 (0:ℝ),∀p∈profiles,0≤xcut p → 0≤ycut s.P.r 1 p → a<s.L p := by
    apply caps.eventually_forall_of_forall_eventually
    intro p hp
    by_cases hx : 0≤xcut p
    swap
    · have hh : Continuous (fun z : ℝ×Cap=>xcut z.2) := by unfold xcut;fun_prop
      exact ((hh.tendsto (0,p)).eventually_lt_const (not_le.mp hx)).mono (fun _ h h'=> (h.not_ge h').elim)
    by_cases hy : 0≤ycut s.P.r 1 p
    swap
    · have hh : Continuous (fun z : ℝ×Cap=>ycut s.P.r 1 z.2) := by unfold ycut xcut;fun_prop
      exact ((hh.tendsto (0,p)).eventually_lt_const (not_le.mp hy)).mono (fun _ h _ h'=> (h.not_ge h').elim)
    have hh : Continuous (fun z : ℝ×Cap=>s.L z.2) := by unfold L;fun_prop
    exact (continuousAt_fst.eventually_lt hh.continuousAt (s.L0 w hr p hp hx hy)).mono fun _ h _ _=>h
  obtain ⟨a,ha,hb⟩ := ((show ∀ᶠa in 𝓝[>] (0:ℝ),a∈Ioo 0 1 from Ioo_mem_nhdsGT zero_lt_one).and
    (hc.filter_mono nhdsWithin_le_nhds)).exists
  exact ⟨a,ha.1,ha.2,hb⟩

theorem uniform {P : SecPair.Base} {v : Diff} (w : Lobe P) (hr : P.r≠0) (h : strict P v) :
    ∃a>0,a<1 ∧ ∀ᶠ s in 𝓝 (zeroStep P v),s.useful a := by
  let s:=zeroStep P v
  obtain ⟨a,ha,hb,hl⟩:=s.lower w hr
  refine ⟨a,ha,hb,caps.eventually_forall_of_forall_eventually ?_⟩
  intro p hp
  have hm : s.stretch a p=1:=move0 ..
  have hd:=st_cont ha
  have he : ∀ᶠ z : Step×Cap in 𝓝 (s,p), 1/2<z.1.stretch a z.2 :=
    hd.continuousAt.eventually_const_lt (by change 1/2<s.stretch a p;rw [hm];norm_num)
  apply he.and
  by_cases hx : 0≤xcut p
  swap
  · have hh : Continuous (fun z : Step×Cap=>xcut z.2) := by unfold xcut;fun_prop
    exact ((hh.tendsto (s,p)).eventually_lt_const (not_le.mp hx)).mono (fun _ h h'=> (h.not_ge h').elim)
  by_cases hy : 0≤ycut s.P.r 1 p
  swap
  · have hh : Continuous (fun z : Step×Cap=>ycut z.1.P.r (z.1.stretch a z.2) z.2) := by
      unfold ycut xcut Step.P SecPair.Base.r;fun_prop
    rw [←hm] at hy
    exact ((hh.tendsto (s,p)).eventually_lt_const (not_le.mp hy)).mono (fun _ h _ h'=> (h.not_ge h').elim)
  have hh:=hl p hp hx hy
  have hk : 0<s.U p := by rw [show s.U p=s.L p by simp [U,L,s,zeroStep,a',b',t]];exact ha.trans hh
  have hu : Continuous (fun z : Step×Cap=>z.1.U z.2) := by
    unfold U a' b' A b t Step.v Diff.H Diff.B Diff.C Diff.W Step.P SecPair.Base.a SecWeak.A
      SecPair.Base.u SecPair.Base.v SecPair.Base.x SecPair.Base.r;fun_prop
  have hv : Continuous (fun z : Step×Cap=>z.1.L z.2) := by
    unfold L A b Step.P SecPair.Base.a SecWeak.A SecPair.Base.u SecPair.Base.v SecPair.Base.x SecPair.Base.r;fun_prop
  have hw:=v_cont (z:=(s,p)) (ha.trans hh).ne'
  filter_upwards [hv.continuousAt.eventually_const_lt hh,hu.continuousAt.eventually_const_lt hk,
    hw.eventually_const_lt (value0 h hp (ha.trans hh).ne')] with z hh hk hw _ _
  exact ⟨hh,hk,hw⟩
end Step
end Chambers.Fence.Crowd.Stress
