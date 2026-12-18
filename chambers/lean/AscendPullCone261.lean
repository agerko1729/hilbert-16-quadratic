import AscendPullPoly261
import AscendClockGuide261

/-! The open cone of parameter velocities whose opposite
graph response is strictly below the square estimate. -/
open Set Filter
open scoped Topology
noncomputable section
namespace Chambers.Ascend
open FourCycles (Params)
open FourCycles.Variation (κ b₀)
open Bautin.Sky.Pull (V)
variable {p : Params} {x : ℝ} {f : ℝ → Base} {d : Base}

def turned (p : Params) (d : Base) : Base :=
  (-d.1,p.e*d.1-p.A*d.2.1,d.2.2-2*p.j*d.1/p.A)

def forward (p : Params) (d : Base) : Prop :=
  0<p.direction.A ∧ 0<d.1 ∧ κ p<0 ∧
    p.direction.A*(turned p d).2.1<d.1*(V p).2.1 ∧
    p.direction.A*(turned p d).2.2<d.1*(V p).2.2

theorem forward_near (hp : LargerSide p) (hs : forward p d) :
    ∀ᶠ z in 𝓝 (base p,d), forward (fit p z.1) z.2 := by
  have ha := hp.pos
  have hq := hp.left
  have hh : 0<(base p).1 := ha
  let P := fun z : Base × Base => fit p z.1
  have h₀ : P (base p,d)=p := original p
  have hD : ContinuousAt (fun z => (P z).direction.A) (base p,d) := by
    simp only [P,Params.direction,fit,Params.k];fun_prop (disch:=positivity)
  have hk : ContinuousAt (fun z => κ (P z)) (base p,d) := by
    simp only [κ,P,fit,Params.R,Params.xNull];fun_prop (disch:=positivity)
  have hv : ContinuousAt (fun z => V (P z)) (base p,d) := by
    unfold V
    simp only [κ,Params.R,Params.xNull,P,fit,b₀,FourCycles.Variation.lam,Params.t,Params.direction,Params.k]
    fun_prop (disch:=positivity)
  have hu : ContinuousAt (fun z => turned (P z) z.2) (base p,d) := by
    simp only [turned,P,fit];fun_prop (disch:=positivity)
  have ht : ContinuousAt (fun z : Base × Base => z.2.1) (base p,d) := continuousAt_snd.fst
  rw [←h₀] at hs
  filter_upwards [hD.eventually_mem (Ioi_mem_nhds hs.1),ht.eventually_mem (Ioi_mem_nhds hs.2.1),
    hk.eventually_mem (Iio_mem_nhds hs.2.2.1),
    (hD.fun_mul hu.snd.fst).eventually_lt (ht.fun_mul hv.snd.fst) hs.2.2.2.1,
    (hD.fun_mul hu.snd.snd).eventually_lt (ht.fun_mul hv.snd.snd) hs.2.2.2.2] with z hA hd hk he hj
  exact ⟨hA,hd,hk,he,hj⟩

theorem pivot_forward (hp : LargerSide p) (ha : 0<p.direction.A) (hk : κ p<0) {s c b : ℝ}
    (hs : p.q^2/p.A<s) (hb : 0<b) : forward p (Joint.pivot p s+c • rad-b • bias).2 := by
  have ht := mul_lt_mul_of_neg_left ((div_lt_iff₀ hp.pos).mp hs) hk
  have hd : (Joint.pivot p s+c • rad-b • bias).2=
      (p.direction.A,p.direction.e-κ p*s,p.direction.j-b₀ p-b) := by
    simp [Joint.pivot,Joint.pure,rad,bias,shear]
  rw [hd]
  refine ⟨ha,ha,hk,mul_lt_mul_of_pos_left ?_ ha,mul_lt_mul_of_pos_left ?_ ha⟩
  · simp only [turned,V];linarith only [ht]
  simp only [turned,V];linarith only [hb]

theorem flip_rate (hx : 0<(f x).1) (hd : HasDerivAt f d x) :
    HasDerivAt (fun t => base (fit p (f t)).flipped) ((1/(f x).1^2) • turned (fit p (f x)) d) x := by
  have h₁ := (hasDerivAt_const x (1:ℝ)).fun_div hd.fst hx.ne'
  have ha : HasDerivAt (fun t => (f t).1) d.1 x := hd.fst
  have he : HasDerivAt (fun t => (f t).2.1) d.2.1 x := hd.snd.fst
  have hj : HasDerivAt (fun t => (f t).2.2) d.2.2 x := hd.snd.snd
  have h₂ := he.fun_neg.fun_div ha hx.ne'
  have h₃ := hj.fun_div (ha.fun_pow 2) (pow_ne_zero 2 hx.ne')
  apply (h₁.prodMk (h₂.prodMk h₃)).congr_deriv
  ext <;> simp [turned,fit] <;> field_simp <;> ring

end Chambers.Ascend