import OvalZoom261
import NeutralDense261

/-! Passage through zero shear. Neutral returns on that hyperplane
    are avoided by a constant drift with unchanged leading pair. -/
open Set Filter
open scoped Topology
noncomputable section
namespace Chambers.Fence.Fact
open Offset (Raw)
variable {p : Raw} {m n : Plane}

theorem stable (h : Ends p m n) (hm : 0<tr p.make m) (hn : 0<tr p.make n) :
    ∀ᶠ f in 𝓝 p.make, ∀ q : Raw, q.make=f → Oval q →
      ∃ r s, Ends q r s ∧ 0<tr f r ∧ 0<tr f s := by
  have hl : LeadingRegular p.make := fun u hu hz => h.toOval.infinity
    ⟨u,hu,by simp [ang,hz],.inl hz⟩
  obtain ⟨b,hb,he⟩ := Zeros.exists_bijections hl h.simple
  have hlim (x : Plane) (hx : vel p.make x=0) : Tendsto (b x) (𝓝 p.make) (𝓝 x) :=
    by simpa only [(hb x hx).start] using (hb x hx).continuous.tendsto
  have hu (x : Plane) (hx : vel p.make x=0) (hv : 0<tr p.make x) :
      ∀ᶠ g in 𝓝 p.make, 0<det g (b x g) ∧ 0<tr g (b x g) := by
    have hprod := tendsto_id.prodMk_nhds (hlim x hx)
    exact (((Zeros.det_continuous.tendsto _).comp hprod).eventually (Ioi_mem_nhds (h.pos x hx))).and
      (((Zeros.tr_continuous.tendsto _).comp hprod).eventually (Ioi_mem_nhds hv))
  have ha := ((continuous_snd.tendsto _).comp (hlim m h.top)).eventually (Ioi_mem_nhds h.high)
  have hc := ((continuous_snd.tendsto _).comp (hlim n h.bot)).eventually (Iio_mem_nhds h.low)
  filter_upwards [he,hu m h.top hm,hu n h.bot hn,ha,hc] with f he ht hv h₁ h₂ q hq hO
  subst f
  refine ⟨b m _,b n _,⟨hO,h₁,h₂,he.1 h.top,he.1 h.bot,ht.1,hv.1,?_⟩,ht.2,hv.2⟩
  intro z hz
  obtain ⟨x,hx,rfl⟩ := he.2.2 hz
  rcases h.list x hx with h|h <;> simp [h]

def sample : Shape := ⟨1/2,1,-6,10⟩
theorem sample_strip : sample.Strip 0 := by
  constructor
  · constructor <;> norm_num [sample]
  · norm_num [sample,Shape.width]
  · norm_num [sample,Shape.start,Shape.d]
  norm_num [sample,Shape.stop,Shape.d]

def drift (t : ℝ) : Raw := {sample.curve 0 with g:=1+2*t}
theorem move (t : ℝ) : (drift t).make=Unfold.drift (sample.F 0) t := by
  ext i
  fin_cases i <;> simp [Raw.make,drift,Shape.F,sample,Shape.curve,Unfold.drift] <;> ring

theorem bridge_raw : ∃ (p : Raw) (m n : Plane), Ends p m n ∧ p.B=0 ∧
    0<tr p.make m ∧ 0<tr p.make n ∧ p.make∈U := by
  have h := sample_strip
  have hl := (Unfold.drift_limit (sample.F 0)).eventually (stable h.ends h.tm h.tn)
  have ho : ∀ᶠ t in 𝓝 (0:ℝ), Oval (drift t) := by
    filter_upwards [Ioi_mem_nhds (show -(1/2:ℝ)<0 by norm_num)] with t ht
    exact ⟨h.ends.lo,h.ends.hi,h.ends.gap,by change 0<1+2*t;change -(1/2:ℝ)<t at ht;linarith⟩
  obtain ⟨t,ht,he,hp⟩ := ((Unfold.often ⟨M,h.tm.ne'⟩).and_eventually (hl.and ho)).exists
  obtain ⟨m,n,he,hm,hn⟩ := he _ (move t) hp
  rw [←move] at hm hn ht
  exact ⟨_,m,n,he,rfl,hm,hn,he.regular hm.ne' hn.ne' ht⟩
end Chambers.Fence.Fact
