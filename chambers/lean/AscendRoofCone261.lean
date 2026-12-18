import AscendRoofBound261

/-! Open cone of velocities with strictly increasing
opposite splitting in the single-nest chamber. -/
open Set Filter
open scoped Topology
noncomputable section
namespace Chambers.Ascend
open FourCycles (Params)
open FourCycles.Variation (κ b₀)
open Bautin.Sky.Pull (W₀ V cost)
open Bautin.Sky (Flight Roof slope)
variable {p : Params} {x : ℝ} {f : ℝ → Base} {d : Base}

def outward (p : Params) (d : Base) : Prop :=
  0<p.direction.A ∧ 0<d.1 ∧ 1/2≤p.q ∧
    d.1*(W₀ p).2.1<p.direction.A*(turned p d).2.1 ∧
    d.1*(W₀ p).2.2<p.direction.A*(turned p d).2.2

theorem outward_near (hp : LargerSide p) (hs : outward p d) :
    ∀ᶠ z in 𝓝 (base p,d), outward (fit p z.1) z.2 := by
  have ha := hp.pos
  have hq := hp.left
  have hh : 0<(base p).1 := ha
  let P := fun z : Base × Base => fit p z.1
  have h₀ : P (base p,d)=p := original p
  have hD : ContinuousAt (fun z => (P z).direction.A) (base p,d) := by
    simp only [P,Params.direction,fit,Params.k];fun_prop (disch:=positivity)
  have hk : ContinuousAt (fun z => κ (P z)) (base p,d) := by
    simp only [κ,P,fit,Params.R,Params.xNull];fun_prop (disch:=positivity)
  have hv : ContinuousAt (fun z => W₀ (P z)) (base p,d) := by
    unfold W₀ cost V
    simp only [κ,Params.R,Params.xNull,P,fit,b₀,FourCycles.Variation.lam,Params.t,Params.direction,Params.k]
    fun_prop (disch:=positivity)
  have hu : ContinuousAt (fun z => turned (P z) z.2) (base p,d) := by
    simp only [turned,P,fit];fun_prop (disch:=positivity)
  have ht : ContinuousAt (fun z : Base × Base => z.2.1) (base p,d) := continuousAt_snd.fst
  rw [←h₀] at hs
  filter_upwards [hD.eventually_mem (Ioi_mem_nhds hs.1),ht.eventually_mem (Ioi_mem_nhds hs.2.1),
    (ht.fun_mul hv.snd.fst).eventually_lt (hD.fun_mul hu.snd.fst) hs.2.2.2.1,
    (ht.fun_mul hv.snd.snd).eventually_lt (hD.fun_mul hu.snd.snd) hs.2.2.2.2] with z hA hd he hj
  exact ⟨hA,hd,hs.2.2.1,he,hj⟩

theorem pivot_outward (hp : LargerSide p) (ha : 0<p.direction.A) (hk : κ p≤0)
    (hq : 1/2≤p.q) {s c b : ℝ} (hs : 0<s) (hb : 0<b) :
    outward p (Joint.pivot p 0-s • shear+c • rad+b • bias).2 := by
  have hd : (Joint.pivot p 0-s • shear+c • rad+b • bias).2=
      (p.direction.A,p.direction.e-s,p.direction.j-b₀ p+b) := by
    simp [Joint.pivot,Joint.pure,rad,bias,shear]
  rw [hd]
  refine ⟨ha,ha,hq,mul_lt_mul_of_pos_left ?_ ha,mul_lt_mul_of_pos_left ?_ ha⟩
  · simp only [turned,W₀,cost,V,max_eq_left (neg_nonneg.mpr hk)]
    linarith only [mul_pos hp.pos hs]
  simp only [turned,W₀,V];linarith only [hb]

theorem before_roof (hd : HasDerivAt f d x) (hp : LargerSide (fit p (f x)))
    (hs : outward (fit p (f x)) d) (u : Flight (fit p (f x)).flipped) (hu : u.firstValue≤slope u.b) :
    ∀ᶠ t in 𝓝[<] x, LargerSide (fit p (f t)) → Nonempty (Roof (fit p (f t)).flipped) := by
  let r := fit p (f x)
  let F := fun t => base (fit p (f t)).flipped
  let a := r.direction.A
  let b := 1/r.A^2
  let D := turned r d
  let c := fun t => -((F t).1-(F x).1)/a
  have ha : 0<a := hs.1
  have hA : 0<r.A := hp.pos
  have hb : 0<b := by unfold b;positivity
  have hfd : HasDerivAt F (b • D) x := flip_rate hA hd
  have hc : HasDerivAt c (b*d.1/a) x := by
    have hi : HasDerivAt (fun t => (F t).1) (b*(-d.1)) x := hfd.fst
    simpa [c] using ((hi.sub_const (F x).1).fun_neg.div_const a)
  have h₀ : c x=0 := by simp [c]
  have hn := before_pos hc.fun_neg (neg_neg_of_pos (div_pos (mul_pos hb hs.2.1) ha)) (by simp [h₀])
  obtain ⟨M,_,hM⟩ := Bautin.Sky.Pull.roof u hp hs.2.2.1 hu
  have step (K y z : ℝ) (g : ℝ → ℝ) (hg : HasDerivAt g (b*y) x) (he : d.1*z<a*y) :
      ∀ᶠ t in 𝓝[<] x, g t+(c t)^2*K<g x+c t*z := by
    have hr : b*d.1/a*z-b*y<0 := by
      have he' : d.1*z/a<y := (div_lt_iff₀ ha).mpr (by linarith only [he])
      rw [show b*d.1/a*z=b*(d.1*z/a) by ring]
      exact sub_neg.mpr (mul_lt_mul_of_pos_left he' hb)
    have hv := (hc.mul_const z).fun_sub ((hg.sub_const (g x)).fun_add ((hc.fun_pow 2).mul_const K))
    simp only [h₀,zero_pow (by norm_num : (1:ℕ)≠0),Nat.reduceSub,mul_zero,zero_mul,add_zero] at hv
    have hs := before_pos hv hr (by simp [h₀])
    filter_upwards [hs] with t ht
    linarith only [ht]
  have he := step 0 D.2.1 (W₀ r).2.1 _ hfd.snd.fst hs.2.2.2.1
  have hj := step M D.2.2 (W₀ r).2.2 _ hfd.snd.snd hs.2.2.2.2
  filter_upwards [hn,he,hj] with t ht he hj h
  apply hM (c t) (neg_pos.mp ht) _ h.mirror rfl rfl _ _ hj
  · change (F t).1=(F x).1+c t*(-a)
    unfold c;field_simp;ring
  rw [mul_zero,add_zero] at he
  exact he.le

end Chambers.Ascend