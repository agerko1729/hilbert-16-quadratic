import SkiesRowanSlope261
open Set Filter Function
open scoped Topology
noncomputable section
namespace Chambers.Skies.Median.Haven.Rowan
open Ascend Ascend.Basin
open FourCycles (Params)
open FourCycles.Variation (κ b₀)
open FourCycles.One.Stable (Cross)
open Bautin.Sky (Flight)
open Ascend.Joint
open Ascend.Motion (col)
open Bautin.Sky.Press (V)
open FourCycles
open Yew (speed pull)
variable {m:Maps} {p:Params} {D:Point→ℝ} {u:Point} {x y d e:ℝ}

variable {t:ℝ}

open Bautin.Sky (off dip g res)
open Bautin.Sky.Pull (Q_D Qy)
open FourCycles.Confinement (c₁ c₂)
variable {v:Flight p}


theorem wall (h:Area p) (hq:0<p.q) (he:p.C<0):
    ∀ᶠu in 𝓝 (code p,(0:ℝ)),∀y∈Icc (0:ℝ) 1,H (form u.1) y u.2=0→ rateZ (form u.1) y u.2<0:=by
  apply isCompact_Icc.eventually_forall_of_forall_eventually
  intro y hy
  let a:=((code p,(0:ℝ)),y)
  have hq':0<a.1.1.1.1:=hq
  by_cases hc:H p y 0=0
  · have hu:ContinuousAt (fun z:(Patch×ℝ)×ℝ=>rateZ (form z.1.1) z.2 z.1.2) a:=by
      simp only [rateZ,diff,c₁,c₂,Params.t,Basin.form];fun_prop (disch:=positivity)
    exact (hu.eventually_lt_const (down h hq he hy hc)).mono (fun _ hh _=>hh)
  have hu:ContinuousAt (fun z:(Patch×ℝ)×ℝ=>H (form z.1.1) z.2 z.1.2) a:=by
    simp only [H,poly,c₁,c₂,Params.t,Basin.form];fun_prop (disch:=positivity)
  exact (hu.eventually_ne hc).mono (fun _ hh hw=>(hh hw).elim)
theorem floor (v:Flight p) (hy:0<y) (hm:IsLocalMin (S v) y):
    H p (s y) (S v y)=0 ∧ 0≤rateZ p (s y) (S v y):=by
  have hr:=hm.hasDerivAt_eq_zero (rate v hy)
  have hz: H p (s y) (S v y)=0:=(div_eq_zero_iff.mp hr).resolve_right (mul_pos hy (pos v hy)).ne'
  refine ⟨hz,le_of_not_gt fun he=>?_⟩
  let J:=fun y=>H p (s y) (S v y)
  have a:=s_D hy
  have b:=(rate v hy).congr_deriv hr
  have hd:HasDerivAt J (rateZ p (s y) (S v y)*(1/(1+y)^2)) y:=by
    have h₁:=((a.const_mul 2).const_sub (1+p.q)).mul (b.pow 2)
    have h₂:=(a.sub ((a.const_sub 1).const_mul p.A)).mul b
    apply ((h₁.add h₂).add ((poly_D p (s y)).comp y a)).congr_deriv
    dsimp [rateZ];ring
  have hf:deriv (fun z=> -J z) y>0:=by
    rw [hd.fun_neg.deriv];exact neg_pos.mpr (mul_neg_of_neg_of_pos he (by positivity))
  have hi:=eventually_nhdsWithin_sign_eq_of_deriv_pos hf (neg_eq_zero.mpr hz)
  obtain ⟨r,hr,hR⟩:=Metric.eventually_nhds_iff.mp (hi.and hm)
  let u:=y+r/2
  have hu:y<u:=lt_add_of_pos_right _ (half_pos hr)
  have hl (x:ℝ) (hx:x∈Ioc y u):J x<0 ∧ S v y≤S v x:=by
    have hg:dist x y<r:=by rw [Real.dist_eq,abs_of_pos (sub_pos.mpr hx.1)];dsimp [u] at hx;linarith only [hr,hx.2]
    obtain ⟨hj,hk⟩:=hR hg
    exact ⟨neg_pos.mp (sign_eq_one_iff.mp (hj.trans (sign_pos (sub_pos.mpr hx.1)))),hk⟩
  have hv:StrictAntiOn (S v) (Icc y u):=by
    refine strictAntiOn_of_deriv_neg (convex_Icc ..)
      (fun x hx=>(rate v (hy.trans_le hx.1)).continuousAt.continuousWithinAt) ?_
    intro x hx
    rw [interior_Icc] at hx
    have hg:=hy.trans hx.1
    rw [(rate v hg).deriv]
    exact div_neg_of_neg_of_pos (hl x ⟨hx.1,hx.2.le⟩).1 (mul_pos hg (pos v hg))
  exact (hv ⟨le_rfl,hu.le⟩ ⟨hu.le,le_rfl⟩ hu).not_ge (hl u ⟨hu,le_rfl⟩).2
end Chambers.Skies.Median.Haven.Rowan