import AscendMixedSafe261
import AscendFenceMin261

/-! A strict upper comparison graph with the same angular
directions as a reference mixed saddle connection. -/
open Set Filter Function
open scoped Topology
noncomputable section
namespace Chambers.Bautin.Sky
open FourCycles (Params)

structure Fence (p : Params) where
  region : Ascend.LargerSide p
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
  strict : ∀ y, 0<y → ratioTerm y*Flight.run p (tangent y) y<res p (tangent y) y

namespace Fence
variable {p : Params} (u : Fence p) {y : ℝ} {a : Plane} {v : Space} {z : ℝ → Space}

def path (y : ℝ) := rail p (u.tangent y) y
def excess (y : ℝ) := res p (u.tangent y) y-u.ratioTerm y*Flight.run p (u.tangent y) y
theorem pos (hy : 0<y) : 0<u.excess y := sub_pos.mpr (u.strict y hy)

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
  have ht := u.region.left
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

end Fence
end Chambers.Bautin.Sky
