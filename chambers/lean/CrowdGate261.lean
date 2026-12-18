import CrowdSign261

/-! The weak sign and the local robust one-ray test.
The normal-coordinate argument follows TestFocus261 and
TestSafe261 with the cone replaced by a persistent station count. -/
open Set Filter
open scoped Topology
noncomputable section
namespace Chambers.Fence.Crowd
open Chambers.Affine
open Offset (Raw)
open Tests (Normal right X recenter pack vary_limit rate ratio)
variable {p : Raw} {f : Coeff} {m : Plane}

def Stable (f : Coeff) := ∀ᶠ g in 𝓝 f,condition (right (Tests.unpack g))

theorem stable (h : condition (right (Tests.unpack f))) (hs : SimpleZeros (right (Tests.unpack f)).make) : Stable f := by
  let v (f : Coeff) := right (Tests.unpack f)
  have hc : Continuous (fun g => (v g).make) := by simp only [v,right,Tests.unpack,Raw.make];fun_prop
  have hq : Continuous (fun g => (v g).q) := by simp only [v,right,Tests.unpack];fun_prop
  have hb : Continuous (fun g => (v g).B) := by simp only [v,right,Tests.unpack];fun_prop
  have hg : Continuous (fun g => (v g).g) := by simp only [v,right,Tests.unpack];fun_prop
  have hd : Continuous (fun g => (v g).B^2+4*(1-(v g).q)*(v g).C) := by simp only [v,right,Tests.unpack];fun_prop
  filter_upwards [(hc.tendsto f).eventually (h.2.2.near h.1.infinity hs),
    (hq.tendsto f).eventually (Ioo_mem_nhds h.1.lo h.1.hi),
    (hb.tendsto f).eventually (Ioi_mem_nhds h.2.1),
    (hg.tendsto f).eventually (Ioi_mem_nhds h.1.offset),
    (hd.tendsto f).eventually (Iio_mem_nhds h.1.gap)] with g hu hq hb hg hd
  exact ⟨⟨hq.1,hq.2,hd,hg⟩,hb,hu⟩

theorem nonneg (h : Normal f) (hh : Stable f) (ht : tr f 0=0) (hd : 0<det f 0) : 0≤Hopf.first f 0 := by
  by_contra! he
  have hb := Wheel.weak_birth h.zero ht hd (t:=1) (by simpa using he) (K:=univ) univ_mem
  have ha := (Wheel.bias_limit f 1).eventually hh
  obtain ⟨d,⟨⟨G,hg,_⟩,ha⟩,hp⟩ := ((hb.and ha).and self_mem_nhdsWithin).exists
  change 0<d at hp
  have ht' : tr (Wheel.bias f (1*d)) 0≠0 := by rw [Wheel.bias_tr,ht];linarith
  have hu := ((test (h.biased _) ha ht').2 _ hg.1.1.1 hg.1.2.2).1
  rw [field_trace,Wheel.bias_tr,ht] at hu
  linarith only [hp,hu]

theorem positive (h : Normal f) (hh : Stable f)
    (ht : tr f 0=0) (hd : 0<det f 0) : 0<Hopf.first f 0 := by
  have hv := h.pole.ne'
  have ha : rate f ≠ 0 := by
    unfold rate
    refine div_ne_zero ?_ (pow_ne_zero _ (div_pos (Real.sqrt_pos.mpr hd) h.pole).ne')
    intro he
    unfold ratio at he
    field_simp at he
    have hp : 0 < f 4*(1+2*f 3)*(-f 8*f 7) := by
      have hh := hh.self_of_nhds
      have hq : 0<f 3 := hh.1.lo
      have hb : f 4<0 := neg_pos.mp hh.2.1
      have ho : -f 8*f 7<0 := neg_pos.mp hh.1.offset
      exact mul_pos_of_neg_of_neg (mul_neg_of_neg_of_pos hb (by linarith)) ho
    have hu : f 4*f 7=(1+2*f 3)*f 8 := by linarith only [he]
    rw [show f 4*(1+2*f 3)*(-f 8*f 7) = -(f 4*f 7)*((1+2*f 3)*f 8) by ring,←hu] at hp
    linarith only [hp,sq_nonneg (f 4*f 7)]
  have hc := (vary_limit f).eventually (eventually_eventually_nhds.mpr hh)
  have hn : ∀ᶠ u in 𝓝 (0:ℝ), 0 ≤ Hopf.first f 0+rate f*u := by
    filter_upwards [hc] with u hu
    rw [←h.difference ht hd]
    obtain ⟨hb,he,hz⟩ := h.varied u
    exact nonneg hb hu (hz.trans ht) (he.symm ▸ hd)
  rcases lt_or_gt_of_ne ha with ha|ha
  · obtain ⟨u,hu,hp⟩ := ((hn.filter_mono (nhdsWithin_le_nhds (s:=Ioi (0:ℝ)))).and self_mem_nhdsWithin).exists
    linarith only [hu,mul_neg_of_neg_of_pos ha (show 0<u from hp)]
  obtain ⟨u,hu,hp⟩ := ((hn.filter_mono (nhdsWithin_le_nhds (s:=Iio (0:ℝ)))).and self_mem_nhdsWithin).exists
  linarith only [hu,mul_neg_of_pos_of_neg ha (show u<0 from hp)]


theorem twice (p : Raw) : right (right p)=p := by cases p;simp [right]
theorem rec_stable (h : condition p) (hs : SimpleZeros p.make) (hz : vel p.make m=0) :
    Stable (recenter (right p) (X m)) := by
  have hv : vel (right p).make (X m)=0 := by
    rw [←Tests.mx_formula,(Tests.map_right p).forward,Node.neg_vel,hz,neg_zero,act_zero]
  exact stable (by rwa [pack hv,twice]) (by rwa [pack hv,twice])

theorem negative_first (h : condition p) (hs : SimpleZeros p.make)
    (hz : vel p.make m=0) (hy : 0<m.2) (ht : tr p.make m=0) (hd : 0<det p.make m) :
    Hopf.first p.make m<0 := by
  have hv : vel (right p).make (X m)=0 := by
    rw [←Tests.mx_formula,(Tests.map_right p).forward,Node.neg_vel,hz,neg_zero,act_zero]
  have hy' : 0<(X m).2 := hy
  have ht' : tr (right p).make (X m)=0 := by rw [Tests.right_trace,ht,neg_zero]
  have hd' : 0<det (right p).make (X m) := by rwa [Tests.right_det]
  obtain ⟨ha,hb⟩ := (Tests.back hv hy').eigenvalues (X m)
  simp only [act_id,add_neg_cancel] at ha hb
  have hc := Tests.normal (p:=right p) hy'
  have hdet := hb.symm ▸ hd'
  have he := positive hc (rec_stable h hs hz) (ha.trans ht') hdet
  rw [Hopf.first,hc.osc_eq (ha.trans ht') hdet] at he
  have h₁ : 0<Hopf.first (right p).make (X m) := by
    rw [Hopf.first,Tests.modal ht' hd' hy'.ne']
    have heq : Tests.osc (recenter (right p) (X m)) = Tests.model (right p) (X m) := by
      unfold Tests.osc Tests.model ratio Tests.height
      rw [hb];rfl
    rwa [heq] at he
  rw [Tests.right_first ht hd hy.ne'] at h₁
  exact neg_pos.mp h₁
end Chambers.Fence.Crowd