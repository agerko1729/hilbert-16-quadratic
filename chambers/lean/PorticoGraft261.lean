import PorticoLoam261
open Set Filter Function
open scoped Topology ContDiff
noncomputable section
namespace Chambers.Portico
open Chambers.Affine Wheel
variable {f g:Coeff} {p q v w:Plane} {K:Set Plane} {x y t:ℝ}
namespace Local
open Hinge.Pier (Yard)
open FourCycles.Confinement (HasRay ZeroTrace Signed)
open RootsChart
open FourCycles.Confinement.Hopf (Half)
open FourCycles.Focus.General (D4 D6 D8 mode)
variable {H:Signed (field f) 0} {B:Half H} {r s:ℝ} {u:Data}
open Data (model top)
variable {v:Leaf}
def boost (z:Leaf×ℝ):Leaf:=(z.1.1+z.2 • Data.delta top,z.1.2)
def shoot (u:Data):=Data.slide u top
lemma boost_smooth:ContDiff ℝ ω boost:=by unfold boost;fun_prop
@[simp] lemma boost_start (v:Leaf):boost (v,0)=v:=by simp [boost]
lemma boost_center (h:vel v.1 0=0):vel (boost (v,t)).1 0=0:=by
  simp [boost,Data.delta,vel,hom] at h ⊢;exact h
lemma boost_model (u:Data) (s:ℝ):boost ((model u,0),s)=(model (shoot u s),0):=by
  have he:model (Data.slide u top s)=model u+s • Data.delta top:=by
    funext i;fin_cases i <;>simp [model,Data.slide,Data.delta,Data.a,Data.b,Data.c,Data.d] <;> ring
  exact Prod.ext he.symm rfl
lemma boost_score:Data.score (shoot u t)=Data.score u+3*t:=by simp [shoot,Data.slide,Data.score,top,Data.a,Data.c];ring
lemma boost_pref (w:Data):Hopf.pref (mark (model u)) 2=Hopf.pref (mark (model w)) 2:=by
  simp [Hopf.pref,mark,FourCycles.Confinement.turnTime,FourCycles.Confinement.freq,field_det]
lemma boost_rate (h:Data.Tower u) (hv:Data.heat u= -(1/5)) {H:Signed (field (model u)) 0} (B:Half H):
    0<deriv (fun t=>seed B (boost ((model u,0),t),0)) 0:=by
  let G:=fun t=>mark (model (shoot u t))
  have he:G 0=(model u,0):=by simp [G,mark,shoot,Data.slide]
  have hc:Continuous G:=(Data.continuous.comp Data.cont_slide).prodMk continuous_const
  let c:=Hopf.pref (mark (model u)) 2
  have hp:0<c:=Hopf.pref_pos _ _ (weak u)
  have ht:Tendsto G (𝓝 0) (𝓝 (model u,0)):=he ▸ hc.tendsto 0
  have hi:(fun t=>seed B (boost ((model u,0),t),0))=ᶠ[𝓝 0] fun t=>t*(3*c/8):=by
    filter_upwards [ht.eventually (Hopf.jet_form H)] with t ht
    rcases eq_or_ne t 0 with rfl|hn
    · rw [boost_start,seed_zero B Data.zero,(high_jet h hv H).1 2 (by decide),zero_mul]
    have hh:8*D4 (Data.quad (shoot u t))=3*t:=by
      change Hopf.first (model (shoot u t)) 0=_
      rw [Data.first,boost_score,h.flat,zero_add]
    have hq:=right_ne_zero_of_mul (hh.trans_ne (mul_ne_zero (by norm_num: (3:ℝ)≠0) hn))
    rw [boost_model,seed_zero B Data.zero]
    have hx:=ht _ _ _ (FourCycles.Focus.General.F4 _) hq Data.zero (weak _) 2 le_rfl
    change Hopf.jet H (mark (model (shoot u t))) 2=0^0*(Hopf.pref (mark (model (shoot u t))) 2*D4 (Data.quad (shoot u t))) at hx
    rw [hx,boost_pref u];unfold c
    linear_combination Hopf.pref (mark (model u)) 2/8*hh
  rw [( ((hasDerivAt_id' (0:ℝ)).mul_const (3*c/8)).congr_of_eventuallyEq hi).deriv];positivity
structure Tree (H:Signed (field f) 0) where
  L:Leaf→ℝ
  home:L (f,0)=0
  smooth:AnalyticAt ℝ L (f,0)
  solves:∀ᶠv in 𝓝 (f,0),front H (feather (v,L v))=0
  fixes:∀ᶠv in 𝓝 (f,0),front H v=0→L v=0
namespace Tree
variable (k:Tree H)
def aim (z:Leaf×ℝ):Leaf:=feather (boost z,k.L (boost z))
lemma smooth_at:AnalyticAt ℝ k.aim ((f,0),0):=by
  have hi:AnalyticAt ℝ boost ((f,0),0):=boost_smooth.contDiffAt.analyticAt
  exact smooth_feather.contDiffAt.analyticAt.comp (hi.prod (k.smooth.comp_of_eq hi (boost_start _)))
@[simp] lemma origin:k.aim ((f,0),0)=(f,0):=by simp [aim,k.home]
lemma limit:Tendsto k.aim (𝓝 ((f,0),0)) (𝓝 (f,0)):=by simpa only [k.origin] using k.smooth_at.continuousAt.tendsto
lemma start:∀ᶠv in 𝓝 (f,0),Bud H v→k.aim (v,0)=v:=by
  filter_upwards [k.fixes] with v hk hv
  simp [aim,hk hv.2.2]
lemma holds:∀ᶠz in 𝓝 ((f,0),0),Bud H z.1→Bud H (k.aim z):=by
  have hi:Tendsto boost (𝓝 ((f,0),0)) (𝓝 (f,0)):=by simpa only [boost_start] using boost_smooth.continuous.tendsto ((f,0),0)
  filter_upwards [hi.eventually k.solves] with z hk h
  exact ⟨(Hopf.drift_zero _ _ _).trans (boost_center (t:=z.2) h.1),h.2.1,hk⟩
lemma flat {H:Signed (field (model u)) 0} (k:Tree H):∀ᶠt in 𝓝 (0:ℝ),k.aim ((model u,0),t)=boost ((model u,0),t):=by
  have ht:Tendsto (fun t=>boost ((model u,0),t)) (𝓝 0) (𝓝 (model u,0)):=by
    have hc:Continuous (fun t=>boost ((model u,0),t)):=boost_smooth.continuous.comp (continuous_const.prodMk continuous_id)
    simpa only [boost_start] using hc.tendsto 0
  filter_upwards [ht.eventually k.fixes,ht.fst_nhds.eventually (flat_front H (weak u))] with t hi hg
  rw [aim,hi,feather_start]
  rw [boost_model] at hg ⊢
  exact (hg Data.zero).2.mpr Data.trace
end Tree
end Local
end Chambers.Portico
