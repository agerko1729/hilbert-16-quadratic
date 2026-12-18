import DuplexOutline261

/-! A uniform collar of the strong paired region near weak
pulses or the first two repelling jets. -/
open Set Filter
open scoped Topology
noncomputable section
namespace Chambers.Fence.Port
open FourCycles (Params)
open FourCycles.Confinement (HasRay LyapOrder)
open Hopf (Mark displacement)
open Two (model Bay σ spec)
open Ascend (vertex)
variable {p : Params} {m : Plane} {L x R : ℝ}

def Ready (p : Params) := ∀ᶠ f in 𝓝 (model p),∀q,Bay q → model q=f → q.R q.A<0 → Alive q
def Peak (w : Mark) := ∃L x R,x∈Ioo L R ∧ (∀z∈Icc L R,HasRay (field w.1) w.2 z) ∧
  displacement w L<0 ∧ 0<displacement w x ∧ displacement w R<0

theorem uniform {w : Mark} (he : vel w.1 w.2=0) (hr : ∀z∈Icc L R,HasRay (field w.1) w.2 z) :
    (∀ z∈Icc L R,ContinuousAt (fun v => displacement v z) w) ∧
      ∀ᶠ v in 𝓝 w,∀z∈Icc L R,HasRay (field v.1) v.2 z := by
  let a := fun u : Mark × ℝ => ((FourCycles.Flow.coefficients (field u.1.1),u.1.2),u.2)
  have ha : Continuous a := (Hopf.params.comp continuous_fst).prodMk continuous_snd
  have hh := fun z hz => (hr z hz).family ((field_eval _ _).trans he)
  constructor
  · intro z hz
    have hc := (hh z hz).1.continuousAt.comp (f:=fun v => a (v,z)) (x:=w)
      (ha.comp (continuous_id.prodMk continuous_const)).continuousAt
    simpa only [displacement,Function.comp_def,a,FourCycles.Confinement.rayDisp,FourCycles.Flow.field_coefficients] using hc
  apply isCompact_Icc.eventually_forall_of_forall_eventually
  intro z hz
  have ht := (ha.tendsto (w,z)).eventually (hh z hz).2
  simpa only [a,FourCycles.Flow.field_coefficients] using ht

theorem Peak.near {w : Mark} (h : Peak w) (he : vel w.1 w.2=0) : ∀ᶠ v in 𝓝 w,Peak v := by
  obtain ⟨L,x,R,hx,hr,hL,hP,hR⟩ := h
  obtain ⟨hc,hv⟩ := uniform he hr
  have ht := (hx.1.trans hx.2).le
  filter_upwards [hv,(hc _ (left_mem_Icc.mpr ht)).eventually_mem (Iio_mem_nhds hL),
    (hc _ (Ioo_subset_Icc_self hx)).eventually_mem (Ioi_mem_nhds hP),
    (hc _ (right_mem_Icc.mpr ht)).eventually_mem (Iio_mem_nhds hR)] with u hu h₁ h₂ h₃
  exact ⟨L,x,R,hx,hu,h₁,h₂,h₃⟩

theorem Peak.sink (h : Peak (model p,m)) (hs : Strong p m) : Alive p := by
  simp only [Peak,displacement,spec] at h
  obtain ⟨L,x,R,hx,hr,hL,hP,_⟩ := h
  exact hs.of_positive hx.1 (fun z hz => hr z ⟨hz.1,hz.2.trans hx.2.le⟩) hL hP

theorem Outline.collar (h : Outline p m)
    (he : ∀ᶠ w : Mark in 𝓝 (model p,m),∀q,model q=w.1 → Strong q w.2 → Alive q) : Ready p := by
  obtain ⟨b,hb,hc,hu⟩ := h.near
  have ht := (continuousAt_id.prodMk hc).tendsto
  rw [hb] at ht
  filter_upwards [hu,ht.eventually he] with f hh hv q hq he hr
  exact hv q he ((hh q hq he).cold hr)

theorem Alive.ready (h : Alive p) : Ready p := by
  obtain ⟨m,hm,⟨v⟩⟩ := h
  apply hm.outline.collar
  filter_upwards [Affine.nest_lower (v.valid hm) m] with w hw q he hs
  have hh := hw ((he ▸ (Ascend.evalu _ _).symm.trans hs.zero) : vel w.1 w.2=0)
  change ((field (model p)).nest m).encard≤((field w.1).nest w.2).encard at hh
  rw [←he,spec,spec] at hh
  exact ⟨_,hs,pair hs.zero hs.high ((v.count hm.trace.ne).trans hh)⟩

theorem Wall.zero (h : Wall p) : vel (model p) (vertex p)=0 := (Ascend.evalu _ _).symm.trans h.focus.zero
theorem Wall.weak (h : Wall p) : tr (model p) (vertex p)=0 := (Ascend.trace _ _).symm.trans h.focus.weak
theorem Wall.positive (h : Wall p) : 0<det (model p) (vertex p) := by rw [←field_det,spec];exact h.focus.positive
def Pulse (p : Params) := Peak (model p,vertex p)
theorem Wall.pulse (h : Wall p) (hv : Pulse p) : Ready p := by
  apply h.outline.collar
  filter_upwards [Peak.near hv h.zero] with w hw q he hs
  have hh : Peak (model q,w.2) := by rw [he];exact hw
  exact hh.sink hs

theorem Wall.collar (h : Wall p) {n : ℕ} (P : LyapOrder (field (model p)) (vertex p) n)
    (hp : 0<P.c) : Ready p := by
  open FourCycles.Confinement in
  have ht := Chambers.Hopf.zeroTrace h.weak h.positive
  obtain ⟨H⟩ := ht.sectionFlow
  obtain ⟨r,hr,hh⟩ := prod_radius (FourCycles.Confinement.Hopf.hasRay H ht)
  obtain ⟨x,hx,hx'⟩ := Chambers.Hopf.stable_test P ht (mul_pos hp zero_lt_one) hr
  apply h.outline.collar
  filter_upwards [hx',(Chambers.Hopf.params.tendsto (model p,vertex p)).eventually
    (hh.and (FourCycles.Confinement.Hopf.near_good ht))] with w hw hy q he hs
  have hv : vel w.1 w.2=0 := by rw [←he];exact (Ascend.evalu _ _).symm.trans hs.zero
  have ha := hw hv
  simp only [mul_one,displacement,←he,spec] at ha
  simp only [←he,FourCycles.Flow.field_coefficients,spec] at hy
  have hb := FourCycles.Confinement.Hopf.inner_sign (hy.2 hs.zero)
    (mul_pos_of_neg_of_neg hs.trace (show (-1:ℝ)<0 by norm_num))
  obtain ⟨L,hL,hl⟩ := ((show ∀ᶠ L in 𝓝[>] (0:ℝ),L∈Ioo 0 x from Ioo_mem_nhdsGT hx.1).and
    (hb.filter_mono nhdsWithin_le_nhds)).exists
  have hc (z : ℝ) (hz : z∈Icc L x) : HasRay q.field w.2 z :=
    hy.1 z (by rw [abs_of_pos (hL.1.trans_le hz.1)];exact hz.2.trans_lt hx.2) hs.zero (hL.1.trans_le hz.1)
  exact hs.of_positive hL.2 hc (by simpa [σ] using hl (hc L (left_mem_Icc.mpr hL.2.le))) ha

def first (p : Params) := Hopf.first (model p) (vertex p)
theorem Wall.first (h : Wall p) (hv : 0<Port.first p) : Ready p := by
  open FourCycles.Focus.General in
  have ht := Hopf.zeroTrace h.weak h.positive
  have hd : 0<D4 (mode (field (model p)) (vertex p)) := pos_of_mul_pos_right hv (by norm_num)
  have := ht.wpos
  exact h.collar (order ht (F4 _) hd.ne') (mul_pos (by positivity) hd)
theorem Wall.second (h : Wall p) (hv : Port.first p=0) (hw : 0<Hopf.second (model p) (vertex p)) : Ready p := by
  open FourCycles.Focus.General in
  have ht := Hopf.zeroTrace h.weak h.positive
  have hd : D4 (mode (field (model p)) (vertex p))=0 := by simpa [Port.first,Hopf.first] using hv
  have := ht.wpos
  exact h.collar (order ht (F6 _ hd) hw.ne') (mul_pos (by positivity) hw)
end Chambers.Fence.Port