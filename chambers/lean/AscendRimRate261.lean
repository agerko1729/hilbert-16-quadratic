import AscendFour261

/-! A strict lower comparison graph with the same angular
directions as a reference mixed saddle connection. -/
open Set Filter Function
open scoped Topology
noncomputable section
namespace Chambers.Bautin.Sky
open FourCycles (Params)

structure Rim (p : Params) where
  left : 0<p.q
  right : p.q<1
  g_pos : 0<g p
  ref : Params
  qeq : p.q=ref.q
  ceq : p.C=ref.C
  arc : Flight ref
  tangent : ℝ → ℝ
  ratioTerm : ℝ → ℝ
  tangent_rate : ∀ {y}, 0<y → HasDerivAt tangent (ratioTerm y/y) y
  tangent_bound : ∃ C, 0<C ∧ ∀ y, 0<y → |tangent y|≤C
  ratio_bound : ∃ C, 0<C ∧ ∀ y, 0<y → |ratioTerm y|≤C
  end_high : Tendsto tangent atTop (𝓝 (slope arc.b))
  ratioTerm_high : Tendsto ratioTerm atTop (𝓝 0)
  run_pos : ∀ {y}, 0<y → 0<Flight.run p (tangent y) y
  strict : ∀ y, 0<y → res p (tangent y) y<ratioTerm y*Flight.run p (tangent y) y

namespace Rim
variable {p : Params} (u : Rim p) {y : ℝ} {a : Plane} {v : Space} {z : ℝ → Space}

def path (y : ℝ) := rail p (u.tangent y) y
def excess (y : ℝ) := res p (u.tangent y) y-u.ratioTerm y*Flight.run p (u.tangent y) y
theorem neg (hy : 0<y) : u.excess y<0 := sub_neg.mpr (u.strict y hy)

def span (a : Plane) := u.tangent a.2*a.2^2+(off p-a.1)*a.2-dip p
def term (y : ℝ) := 1-p.k*u.tangent y-u.ratioTerm y
def drift (v : Space) := (1+p.q)*v.1.1+u.term (affine v).2*v.1.2+(1-p.A+p.q*off p)*v.2
def dlog (n : ℝ) (v : Space) := u.drift v-n*radial (model p) v
def barrier (n : ℝ) (v : Space) := Real.log (u.span (affine v))+n*Real.log v.2

theorem span_eq (a : Plane) (hy : 0<a.2) : u.span a=(u.path a.2-a.1)*a.2 := by
  dsimp [path,rail,span];field_simp;ring

theorem span_run (a : Plane) : u.span a=Flight.run p (u.tangent a.2) a.2-(vel (model p) a).2 := by
  simp [span,Flight.run,vel,hom,model,g];ring

theorem span_cont (a : Plane) (hy : 0<a.2) : ContinuousAt u.span a := by
  have ht := (u.tangent_rate hy).continuousAt.comp (continuousAt_snd (p:=a))
  unfold span;fun_prop

theorem cofactor (a : Plane) (_hy : 0<a.2) :
    ((2*u.tangent a.2+u.ratioTerm a.2)*a.2+off p-a.1)*(vel (model p) a).2-a.2*(vel (model p) a).1=
      ((1+p.q)*a.1+u.term a.2*a.2+(1-p.A+p.q*off p))*u.span a-a.2*u.excess a.2 := by
  have he : u.ratioTerm a.2*Flight.run p (u.tangent a.2) a.2=res p (u.tangent a.2) a.2-u.excess a.2 := by
    unfold excess;ring
  have ht := u.left
  have h₁ : dip p*(1+p.q)=g p := div_mul_cancel₀ _ (by positivity)
  have h₂ : off p*(1+2*p.q)=p.A-1 := div_mul_cancel₀ _ (by positivity)
  simp [vel,hom,model]
  unfold g at h₁
  unfold span term
  unfold res Flight.run at he
  unfold g at he
  unfold Params.k at he ⊢
  linear_combination a.2*he+(a.1-off p-u.tangent a.2*a.2)*h₁+dip p*h₂

theorem span_rate (hz : Trajectory (model p) z) (t : ℝ) (hw : 0<(z t).2) (hy : 0<(affine (z t)).2) :
    HasDerivAt (fun s => u.span (affine (z s))) (u.drift (z t)*u.span (affine (z t))-(z t).2*(affine (z t)).2*u.excess (affine (z t)).2) t := by
  have hv := hz.affine_rate (t:=t) hw.ne'
  have hx : HasDerivAt (fun t => (affine (z t)).1) ((z t).2*(vel (model p) (affine (z t))).1) t := hv.fst
  have hv' : HasDerivAt (fun t => (affine (z t)).2) ((z t).2*(vel (model p) (affine (z t))).2) t := hv.snd
  have ht := (u.tangent_rate hy).comp t hv'
  have hs := ((ht.fun_mul (hv'.pow 2)).fun_add ((hx.const_sub (off p)).fun_mul hv')).sub_const (dip p)
  apply hs.congr_deriv
  let a := affine (z t)
  have ha : u.drift (z t)=(z t).2*((1+p.q)*a.1+u.term a.2*a.2+(1-p.A+p.q*off p)) := by
    unfold a drift affine
    field_simp
  rw [ha,mul_assoc (z t).2,mul_assoc (z t).2,←mul_sub,←u.cofactor _ hy]
  dsimp [a]
  field_simp
  ring

def rate (n : ℝ) (v : Space) :=
  u.dlog n v-v.2*(affine v).2*u.excess (affine v).2/u.span (affine v)

theorem log_rate (hz : Trajectory (model p) z) (n t : ℝ) (hw : 0<(z t).2)
    (hy : 0<(affine (z t)).2) (hs : 0<u.span (affine (z t))) :
    HasDerivAt (u.barrier n ∘ z) (u.rate n (z t)) t := by
  have hd := ((u.span_rate hz t hw hy).log hs.ne').fun_add (((hz.W t).log hw.ne').const_mul n)
  apply hd.congr_deriv
  unfold rate dlog compact
  dsimp
  field_simp
  ring

end Rim
end Chambers.Bautin.Sky


namespace Chambers.Bautin.Sky.Rim
open FourCycles (Params)
variable {p : Params} (u : Rim p) {y : ℝ} {a : Plane} {v : Space} {z : ℝ → Space}

def sector := {a : Plane | 0<a.2 ∧ 0<u.span a}
def inside := {v : Space | 0<v.2 ∧ affine v∈u.sector}

theorem sector_open : IsOpen u.sector := by
  refine isOpen_iff_mem_nhds.mpr fun a h => ?_
  exact (continuousAt_snd.eventually_mem (Ioi_mem_nhds h.1)).and
    ((u.span_cont _ h.1).eventually_mem (Ioi_mem_nhds h.2))

theorem sector_limit (ha : a∈closure u.sector) : 0<a.2 ∧ 0≤u.span a := by
  have hy : 0≤a.2 := closure_minimal (fun _ h => h.1.le) (isClosed_le continuous_const continuous_snd) ha
  have hd : 0<dip p := div_pos u.g_pos (by linarith [u.left])
  obtain ⟨C,hC,hh⟩ := u.tangent_bound
  have hu : 0<a.2 := by
    rcases hy.eq_or_lt with e|e
    swap;exact e
    let P (a : Plane) := C*a.2^2+(off p-a.1)*a.2
    have hp : Continuous P := by unfold P;fun_prop
    have hf : dip p≤P a := by
      refine closure_minimal ?_ (isClosed_le continuous_const hp) ha
      intro x hx
      have hb := mul_le_mul_of_nonneg_right ((abs_le.mp (hh x.2 hx.1)).2) (sq_nonneg x.2)
      have hc := hx.2
      unfold span at hc
      change dip p≤P x
      unfold P
      linarith only [hb,hc]
    simp [P,←e] at hf
    exact (hd.not_ge hf).elim
  have hr : 0≤u.span a := by
    by_contra! hs
    obtain ⟨w,hw,hz⟩ := mem_closure_iff_nhds.mp ha _ ((u.span_cont _ hu).eventually_mem (Iio_mem_nhds hs))
    exact hz.2.not_gt hw
  exact ⟨hu,hr⟩

theorem inside_open : IsOpen u.inside := by
  refine isOpen_iff_mem_nhds.mpr fun v h => ?_
  exact (continuousAt_snd.eventually_mem (Ioi_mem_nhds h.1)).and
    ((Wheel.chart_cont h.1).eventually_mem (u.sector_open.mem_nhds h.2))

theorem inside_limit (ha : v∈closure u.inside) (hw : 0<v.2) :
    0<(affine v).2 ∧ 0≤u.span (affine v) := by
  have hp : affine v∈closure u.sector := by
    apply mem_closure_iff_nhds.mpr
    intro S hS
    obtain ⟨w,h,hv⟩ := mem_closure_iff_nhds.mp ha _ ((Wheel.chart_cont hw).eventually_mem hS)
    exact ⟨affine w,h,hv.2⟩
  exact u.sector_limit hp

theorem leaves (hz : Trajectory (model p) z) {s : ℝ}
    (hw : 0<(z s).2) (hc : z s∈closure u.inside) (hn : z s∉u.inside) :
    ∀ᶠ t in 𝓝[<] s, z t∉closure u.inside := by
  obtain ⟨hy,he⟩ := u.inside_limit hc hw
  have hh : u.span (affine (z s))=0 := le_antisymm (le_of_not_gt (fun h => hn ⟨hw,hy,h⟩)) he
  have hr := u.neg hy
  have hd := u.span_rate hz s hw hy
  have hf := eventually_nhdsWithin_sign_eq_of_deriv_pos
    (show 0<deriv (fun t => u.span (affine (z t))) s by
      rw [hd.deriv,hh,mul_zero,zero_sub]
      exact neg_pos.mpr (mul_neg_of_pos_of_neg (mul_pos hw hy) hr)) hh
  filter_upwards [hf.filter_mono nhdsWithin_le_nhds,eventually_mem_nhdsWithin] with t he ht' hc
  have hp := (u.inside_limit hc (hz.height_pos hw t)).2
  exact (sign_eq_neg_one_iff.mp (he.trans (sign_neg (sub_neg.mpr ht')))).not_ge hp

theorem remains (hz : Trajectory (model p) z) {s t : ℝ} (hs : z s∈u.inside) (ht : s≤t) :
    z t∈u.inside := by
  by_contra hn
  let S := Icc s t ∩ (z ⁻¹' u.inside)ᶜ
  have hc : IsCompact S := isCompact_Icc.inter_right (u.inside_open.preimage hz.cont).isClosed_compl
  obtain ⟨a,⟨ha,hz'⟩,hm⟩ := hc.exists_isLeast ⟨t,⟨ht,le_rfl⟩,hn⟩
  have hlt : s<a := ha.1.lt_of_ne (fun h => hz' (h ▸ hs))
  have hgood : ∀ᶠ b in 𝓝[<] a, z b∈u.inside := by
    filter_upwards [Ioo_mem_nhdsLT hlt] with b hb
    by_contra hn
    exact hb.2.not_ge (hm ⟨⟨hb.1.le,hb.2.le.trans ha.2⟩,hn⟩)
  have hv := mem_closure_of_tendsto (hz.cont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds) hgood
  obtain ⟨b,h₁,h₂⟩ := (hgood.and (u.leaves hz (hz.height_pos hs.1 a) hv hz')).exists
  exact h₂ (subset_closure h₁)

end Chambers.Bautin.Sky.Rim