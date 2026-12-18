import BautinUpper261

/-! A horizontal pole of the saddle chart has a forced second
order coefficient on its interior separatrix. -/
open Set Filter Function
open scoped Topology
noncomputable section
namespace Chambers.Bautin.Sky
open FourCycles (Params)
variable {p : Params}

def g (p : Params) := p.A/(1+2*p.q)
def west : Space := ((-1,0),0)

theorem left_rise {u : ℝ → ℝ} (hu : Differentiable ℝ u)
    (hl : Tendsto u atBot (𝓝 0)) (h : ∀ᶠ t in atBot, u t ≤ 0 → 0<deriv u t) :
    ∀ᶠ t in atBot, 0<u t := by
  obtain ⟨s,hs⟩ := eventually_atBot.mp h
  filter_upwards [eventually_le_atBot s] with t ht
  by_contra! hn
  have hv (x) (hx : x≤t) : u x≤0 := by
    rcases eq_or_lt_of_le hx with rfl|hx
    · exact hn
    by_contra! he
    apply hn.not_gt
    apply FourCycles.Excursion.upcross hx (fun x _ => hu x) _ he.le
    exact fun _ hw hh => hs _ (hw.2.trans ht) hh.le
  have hm : StrictMonoOn u (Iic t) := by
    apply strictMonoOn_of_deriv_pos (convex_Iic _) hu.continuous.continuousOn
    intro x hx
    have hh : x≤t := (show x∈Iic t from interior_subset hx)
    exact hs _ (hh.trans ht) (hv _ hh)
  have hv := le_of_tendsto hl ((eventually_lt_atBot (t-1)).mono fun x hx =>
    (hm (show x≤t by linarith) (show t-1≤t by linarith) hx).le)
  linarith [hm (show t-1≤t by linarith) (show t≤t from le_rfl) (by linarith)]

def rise (p : Params) (v : Space) :=
  (hom (model p) v.1 v.2).1/v.1.1+v.1.1

def level (a b : ℝ) (v : Space) := a*v.1.1*v.1.2+b*v.2^2

theorem test_level {z : ℝ → Space} (e : Trajectory (model p) z)
    (hz : Tendsto z atBot (𝓝 west)) (hw : ∀ t, 0<(z t).2)
    (hk : p.q<1) {a b : ℝ} (hs : 0<b*(1+p.q)-a*g p) :
    ∀ᶠ t in atBot, 0<level a b (z t) := by
  let A := fun v => rise p v - 2*radial (model p) v
  let B := fun v : Space => a*g p*v.1.1-b*rise p v
  have hm : west.1.1≠0 := by norm_num [west]
  have hA : ContinuousAt A west := by unfold A rise radial hom;fun_prop
  have hB : ContinuousAt B west := by unfold B rise hom;fun_prop
  have ha : A west<0 := by simp [A,rise,west,radial,hom,model]; linarith
  have hb : 0<B west := by simp [B,rise,west,hom,model]; linarith
  have hc : Continuous (level a b) := by unfold level;fun_prop
  have hd (t : ℝ) := (((e.X t).const_mul a).fun_mul (e.Y t)).fun_add (((e.W t).pow 2).const_mul b)
  refine left_rise (fun t => (hd t).differentiableAt)
    (show Tendsto (level a b ∘ z) atBot (𝓝 0) from ?_) ?_
  · rw [←show level a b west=0 by simp [level,west]]
    exact hc.continuousAt.tendsto.comp hz
  filter_upwards [(hA.tendsto.comp hz).eventually (gt_mem_nhds ha),
    (hB.tendsto.comp hz).eventually (lt_mem_nhds hb),
    (continuous_fst.fst.continuousAt.tendsto.comp hz).eventually (eventually_ne_nhds hm)] with t ha hb hn he
  have hh : HasDerivAt (level a b ∘ z)
      (A (z t)*level a b (z t)+B (z t)*(z t).2^2) t := by
    refine (hd t).congr_deriv ?_
    unfold level A B rise compact
    have hv : (hom (model p) (z t).1 (z t).2).2=(z t).1.1*(z t).1.2+g p*(z t).2^2 := by
      simp [hom,model,g];ring
    dsimp only [Pi.pow_apply,Nat.cast_ofNat,Nat.reduceSub]
    rw [hv]
    change (z t).1.1 ≠ 0 at hn
    field_simp
    ring
  change 0<deriv (level a b ∘ z) t
  rw [hh.deriv]
  exact add_pos_of_nonneg_of_pos (mul_nonneg_of_nonpos_of_nonpos ha.le he)
    (mul_pos hb (sq_pos_of_pos (hw t)))

theorem product {z : ℝ → Space} (e : Trajectory (model p) z)
    (hz : Tendsto z atBot (𝓝 west)) (hw : ∀ t, 0<(z t).2)
    (h₁ : 0<p.q) (h₂ : p.q<1) :
    Tendsto (fun t => (affine (z t)).1*(affine (z t)).2) atBot (𝓝 (-g p/(1+p.q))) := by
  have hg : 0<1+p.q := by positivity
  rw [tendsto_order]
  constructor
  · intro a ha
    rw [lt_div_iff₀ hg] at ha
    filter_upwards [test_level e hz hw h₂ (a:=1) (b:= -a) (by linarith)] with t ht
    have hv := hw t
    unfold affine
    dsimp
    field_simp
    unfold level at ht
    linarith
  intro b hb
  have hb := (div_lt_iff₀ hg).mp hb
  filter_upwards [test_level e hz hw h₂ (a:= -1) (b:=b) (by linarith)] with t ht
  have hv := hw t
  unfold affine
  dsimp
  field_simp
  unfold level at ht
  linarith

end Chambers.Bautin.Sky
