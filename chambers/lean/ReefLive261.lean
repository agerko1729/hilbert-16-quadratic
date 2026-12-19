import ReefGuard261
open Set Filter Function
open scoped Topology ContDiff
noncomputable section
namespace Chambers.Rock.Reef
open Offset (Raw)
variable {q B C d τ:ℝ}
open FourCycles.Confinement (Signed ZeroTrace HasRay LyapOrder)
variable {z:Space} {w:Site} {i:Kind}
namespace Lens
open RootsChart
open FourCycles.Confinement.Hopf (band_birth inner_sign near_good localNest Bands)
def Strikes (i:Kind) (a:Arg):=a.1.1.1∈Domain i ∧ 0<a.1.2 ∧ 0<a.2*i.s ∧ D (field (G (read a))) mark a.1.2*i.s<0
def At (f:Coeff) (i:Kind) (a:Arg):=Strikes i a ∧ JoinedIn U f (G (read a))
def Label (f:Coeff) (i:Kind) (z:Space):=center z∈closure {a|At f i a}
def Little (f:Coeff) (m:Plane) (ε:ℝ):=∃G,(field f).PeriodicOrbit G ∧ G⊆Metric.ball m ε
theorem small (hz:z∈Domain i) {ε:ℝ} (hε:0<ε):∀ᶠ a in 𝓝 (center z),Strikes i a →
    Corners.Loaded 2 (G (read a)) mark ∧ Little (G (read a)) mark ε:=by
  have h:=Domain.home hz
  obtain ⟨P,hP⟩:=Domain.jet hz
  obtain ⟨L,hL,hb⟩:=band_birth (n:=2) P h.flat ((field_eval ..).trans (starts _)) hε
  obtain ⟨r,hr,ht⟩:=Hopf.stable_test P h.flat hP hL
  have hv:Tendsto read (𝓝 (center z)) (𝓝 (axis z)):=(readC _).continuousAt
  have hu:Tendsto (eye ∘ read) (𝓝 (center z)) (𝓝 (G (axis z),mark)):=(eyeC h).continuousAt.tendsto.comp hv
  have hg:= (Hopf.params.tendsto (G (axis z),mark)).eventually (hb.and (near_good h.flat))
  have hy:ContinuousAt (fun a:Arg=>a.1.2) (center z):=by fun_prop
  filter_upwards [hv.eventually (Domain.guarded hz),hu.eventually ht,hu.eventually hg,
    hy.eventually_lt_const hr.1] with a h ht hg hx ha
  obtain ⟨hc,hC,hn⟩:=h ha.1 ha.2.2.1
  let f:=G (read a)
  have hf:vel f mark=0:=starts _
  have he:(field f).eval mark=0:=(field_eval ..).trans hf
  obtain ⟨hv,hb⟩:=hg.1 he
  have hg:mark∈(field f).good:=hg.2 he
  have ht':0<(field f).trace mark*i.s:=by rw [field_trace,speed];exact ha.2.2.1
  obtain ⟨y,hy,hm⟩:=((show ∀ᶠ x in 𝓝[>] (0:ℝ),x∈Ioo 0 a.1.2 from Ioo_mem_nhdsGT ha.2.1).and
    ((inner_sign hg ht').filter_mono nhdsWithin_le_nhds)).exists
  have h₀:Bands (D (field f) mark) 0 i.s y:=Bands.start hy.1 (hm (hv y ⟨hy.1,(hy.2.trans hx).trans hr.2⟩))
  have h₁:=h₀.next hy.2 (by rw [mul_neg];exact neg_pos.mpr ha.2.2.2)
  have h₂:=h₁.next hx (by rw [neg_neg];exact ht hf)
  have h₃:2≤(localNest (field f) mark ε).encard:=hb _ hr.2 _ h₂
  obtain ⟨K,hK,hb⟩:=encard_ne_zero.mp (ne_of_gt ((by norm_num:(0:ℕ∞)<2).trans_le h₃))
  exact ⟨hc.hyp hC hn (h₃.trans (encard_mono fun _ h=>h.1)),K,hK.1.1.1,hb⟩
theorem live (hz:z∈Domain i):∀ᶠ a in 𝓝 (center z),Strikes i a → Corners.Loaded 2 (G (read a)) mark:=
  (small hz zero_lt_one).mono fun _ h hh=>(h hh).1
end Lens
end Chambers.Rock.Reef