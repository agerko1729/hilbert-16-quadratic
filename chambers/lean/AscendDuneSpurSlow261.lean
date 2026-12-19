import AscendDuneSpurStem261

open Set Filter
open scoped Topology
noncomputable section
namespace Chambers.Ascend.Dune
open Chambers.Affine
open Offset (Raw)
open Duets (Source Low)
open Bautin.Sky (Pure)
variable {p : Raw} {m : Plane} {f : Coeff} {x : Last.Row} {n : ℕ}

open FourCycles (Params)
open Bautin (model)
open Skies.Median (Access)
variable {c:Params} {z:Plane} {b:Bool} {x y : ℝ}
local notation "param" => Shelf.form
local notation "codeP" => Shelf.code
open FourCycles.One.Stable (Cross)
open Bautin.Sky (Flight Roof)
local notation "Δ" => Duets.D
namespace Arch
open Bautin.Sky (g off dip railA railB bendK res)
open Bautin.Sky.Pull (Rm Ry RV QV Qy Q_D R_D)
open Bautin.Sky.Press (V factor G K H Hm Hy shape tilt)
open FourCycles.Variation (κ b₀ lam)
open Dune.Stream (lo hi)
variable {p:Params} {s t:ℝ}

open FourCycles (Params)
open Channel (Drag Hitch)
open Bautin.Sky (Mismatch)
variable {v:Shelf.Site}

open FourCycles.One (largeRadius index)
variable {a b:ℝ}

open Dune.Course (Lift Track pace power coeff transport)
variable {g:ℝ→Params} {speed:ℝ→ℝ} {d:ℝ→Base}

open Shelf (room)
local notation "idx"=>FourCycles.One.index
variable {k T : ℝ}

namespace Arc
open FourCycles Confinement Restoration One.Stable
open Load (Thread)
variable {b:Positive.Profile} {E:ℝ}

open FourCycles.Variation (κ)
open Motion (col Q)
open Joint (loc)

namespace Loom
open Knit (Key put key)
variable {u w:Shelf.Site} {D:Shelf.Site→ℝ}

namespace Spur
open scoped ContDiff
local notation "bp"=>Ascend.base
variable {a:Scene p m}
local notation "atp"=>Joint.loc

theorem below {J:ℝ→ℝ} (hc:ContinuousAt J t) (h₀:J t=0)
    (h:∀ᶠx in 𝓝[<] t,0<deriv J x):∀ᶠx in 𝓝[<] t,J x<0:=by
  obtain ⟨s,hs,hv⟩:=mem_nhdsLT_iff_exists_Ioo_subset.mp h
  filter_upwards [Ioo_mem_nhdsLT hs] with x hx
  have hu:ContinuousOn J (Icc x t):=by
    intro y hy
    rcases hy.2.eq_or_lt with rfl|he
    · exact hc.continuousWithinAt
    exact (differentiableAt_of_deriv_ne_zero (hv ⟨hx.1.trans_le hy.1,he⟩).ne').continuousAt.continuousWithinAt
  have hJ:StrictMonoOn J (Icc x t):=strictMonoOn_of_deriv_pos (convex_Icc _ _) hu (by
    rw [interior_Icc]; exact fun y hy=>hv ⟨hx.1.trans hy.1,hy.2⟩)
  exact (hJ ⟨le_rfl,hx.2.le⟩ ⟨hx.2.le,le_rfl⟩ hx.2).trans_eq h₀

structure Slow (g:ℝ→Params) (d:ℝ→Base) (t:ℝ):Prop where
  rate:ContinuousAt d t
  base:ContinuousAt (fun x=>bp (g x)) t
  ne:(d t).1≠0
  left:∀ᶠx in 𝓝[<] t,∃a,Track g (d x) a x

namespace Slow
variable (h:Slow g d t)
include h
theorem q (x:ℝ):(g x).q=(g t).q:=by
  obtain ⟨y,a,ha⟩:=h.left.exists
  exact (ha.q x).trans (ha.q t).symm
theorem C (x:ℝ):(g x).C=(g t).C:=by
  obtain ⟨y,a,ha⟩:=h.left.exists
  exact (ha.C x).trans (ha.C t).symm
theorem height (x:ℝ): (g x).A=(g t).A+pace g (d t) t x*(d t).1:=by
  rw [pace,div_mul_cancel₀ _ h.ne];ring

theorem press {r:ℝ} (hr:0<r) (M:ℝ):∀ᶠx in 𝓝[<] t,let c:=pace g (d t) t x
    c<0 ∧ (g x).e-(g t).e-c*(d t).2.1+c*r<0 ∧ (g x).j-(g t).j-c*(d t).2.2+c*r+c^2*M<0:=by
  let w:=pace g (d t) t
  let b:=fun x=>(d x).1/(d t).1
  have hc:ContinuousAt w t:=(h.base.fst.sub continuousAt_const).div_const _
  have hd:ContinuousAt b t:=h.rate.fst.div_const _
  have he:w t=0:=Course.pace_same ..
  have hb:b t=1:=div_self h.ne
  have hu:∀ᶠx in 𝓝[<] t,∃a,Track g (d x) a x ∧ HasDerivAt w (a*b x) x:=by
    filter_upwards [h.left] with z hz
    obtain ⟨a,ha⟩:=hz
    exact ⟨a,ha,((ha.A.sub_const _).div_const _).congr_deriv (mul_div_assoc ..)⟩
  have hv:∀ᶠx in 𝓝[<] t,w x<0:=by
    apply below hc he
    have hP:0<b t:=by rw [hb];norm_num
    filter_upwards [hu,(hd.eventually_mem (Ioi_mem_nhds hP)).filter_mono nhdsWithin_le_nhds] with x hx hb
    obtain ⟨a,hA,hD⟩:=hx
    exact hD.deriv.trans_gt (mul_pos hA.pos hb)
  have hK (U V:ℝ→ℝ) (T:ℝ) (hU:ContinuousAt U t) (hV:ContinuousAt V t)
      (hR:∀x a,Track g (d x) a x→HasDerivAt U (a*V x) x):
      ∀ᶠx in 𝓝[<] t,U x-U t-w x*V t+w x*r+(w x)^2*T<0:=by
    let F:=fun x=>U x-U t-w x*V t+w x*r+(w x)^2*T
    let G:=fun x=>V x-b x*V t+b x*r+2*w x*b x*T
    have hF:ContinuousAt F t:=by unfold F;fun_prop
    have hG:ContinuousAt G t:=by unfold G;fun_prop
    have hP:0<G t:=by simpa [G,hb,he] using hr
    apply below hF (by simp [F,he])
    filter_upwards [hu,(hG.eventually_mem (Ioi_mem_nhds hP)).filter_mono nhdsWithin_le_nhds] with x hx hk
    obtain ⟨a,hA,hD⟩:=hx
    have hm:HasDerivAt F (a*G x) x:=by
      apply (((((hR _ _ hA).sub_const _).fun_sub (hD.mul_const _)).fun_add (hD.mul_const _)).fun_add
        ((hD.fun_pow 2).mul_const _)).congr_deriv
      unfold G;ring
    exact hm.deriv.trans_gt (mul_pos hA.pos hk)
  filter_upwards [hv,hK _ _ 0 h.base.snd.fst h.rate.snd.fst (fun _ _ h=>h.e),
    hK _ _ M h.base.snd.snd h.rate.snd.snd (fun _ _ h=>h.j)] with x hx he hj
  exact ⟨hx,by simpa [w,Ascend.base] using he,hj⟩
end Slow

end Spur
end Loom
end Arc
end Arch
end Chambers.Ascend.Dune
