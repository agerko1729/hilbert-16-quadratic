import PorticoPenn261
open Set Filter Function
open scoped Topology ContDiff
noncomputable section
namespace Chambers.Portico
open Chambers.Affine Wheel
variable {f g:Coeff} {p q v w:Plane} {K:Set Plane} {x y t:ℝ}
namespace Penn
open Data (a b c d H R P score two)
variable {u z:Data} {r s K J l:ℝ}
variable {G:ℝ→Data} {U V:ℝ→ℝ}
lemma curve (hg:HasDerivAt G z t) (hv:HasDerivAt U s t):
    HasDerivAt (fun r=>P (G r) (U r)) (dp (G t) z (U t) s) t ∧
    HasDerivAt (fun r=>R (G r) (U r)) (dr (G t) z (U t) s) t:=by
  have A:HasDerivAt (fun r=>a (G r)) (a z) t:=hg.fst.fst
  have B:HasDerivAt (fun r=>b (G r)) (b z) t:=hg.fst.snd
  have C:HasDerivAt (fun r=>c (G r)) (c z) t:=hg.snd.fst
  have D:HasDerivAt (fun r=>d (G r)) (d z) t:=hg.snd.snd
  constructor
  · apply (((A.fun_mul (hv.fun_pow 2)).fun_add (B.fun_mul hv)).fun_add C).congr_deriv
    simp [dp,P];ring
  apply (((D.fun_mul (hv.fun_pow 2)).fun_sub ((A.const_mul 2).fun_mul hv)).fun_add ((B.const_sub 1).div_const 2)).congr_deriv
  simp [dr,R];ring
lemma motion (hu:HasDerivAt U (W s (U t)) t) (hv:HasDerivAt V (W s (V t)) t)
    (hn:U t≠V t) (hr:U t≠0):HasDerivAt (fun r=>box K J (U r) (V r))
      (s • two (box K J (U t) (V t)) (U t) (V t)) t:=by
  let G:=fun r=>box K J (U r) (V r)
  have hG:DifferentiableAt ℝ G t:=by
    have hU:=hu.differentiableAt
    have hV:=hv.differentiableAt
    have ha:DifferentiableAt ℝ (fun r=>A K J (U r) (V r)) t:=by
      unfold A;fun_prop (disch:=exact pow_ne_zero _ (sub_ne_zero.mpr hn))
    have hN:DifferentiableAt ℝ (fun r=>N K (U r) (V r)) t:=by
      unfold N;fun_prop (disch:=exact sub_ne_zero.mpr hn)
    have hb:DifferentiableAt ℝ (fun r=>B K J (U r) (V r)) t:=by unfold B;fun_prop
    have hd:DifferentiableAt ℝ (fun r=>D K J (U r) (V r)) t:=by
      unfold D;fun_prop (disch:=exact pow_ne_zero _ hr)
    unfold G box;fun_prop
  have hk:∀ᶠr in 𝓝 t,Lock K J (U r) (V r) (G r):=by
    filter_upwards [hu.continuousAt.eventually_ne hr,(hu.continuousAt.sub hv.continuousAt).eventually_ne (sub_ne_zero.mpr hn)] with r hr hn
    exact lock hr (sub_ne_zero.mp hn)
  let z:=s • two (G t) (U t) (V t)
  have h:=hk.self_of_nhds
  obtain ⟨h₁,h₂⟩:=curve hG.hasDerivAt hu
  obtain ⟨h₃,h₄⟩:=curve hG.hasDerivAt hv
  have e₁:=h₁.unique ((hasDerivAt_const t (0:ℝ)).congr_of_eventuallyEq (hk.mono fun _ h=>h.1))
  have e₂:=h₂.unique ((((hu.fun_pow 2).const_add 1).const_mul J).congr_of_eventuallyEq (hk.mono fun _ h=>h.2.2.1))
  have e₃:=h₃.unique ((hv.const_mul K).congr_of_eventuallyEq (hk.mono fun _ h=>h.2.1))
  have e₄:=h₄.unique (((hv.fun_pow 2).const_mul (-K)).congr_of_eventuallyEq (hk.mono fun _ h=>h.2.2.2))
  have j₁:=dp_two (u:=G t) (s:=s) (x:=U t) (y:=V t)
  have j₂:=dr_two (u:=G t) (s:=s) (x:=U t) (y:=V t)
  have j₃:=dp_two (u:=G t) (s:=s) (x:=V t) (y:=U t)
  have j₄:=dr_two (u:=G t) (s:=s) (x:=V t) (y:=U t)
  rw [h.1] at j₁ j₂
  rw [h.2.2.1] at j₂
  rw [swap,h.2.1] at j₃ j₄
  rw [h.2.2.2] at j₄
  simp only [dp,dr,W,Nat.reduceSub,Nat.cast_ofNat,pow_one] at j₁ j₂ j₃ j₄ e₁ e₂ e₃ e₄
  have he:deriv G t=s • two (G t) (U t) (V t):=by
    apply binds hr hn
    · linear_combination e₁-j₁
    · linear_combination e₃-j₃
    · linear_combination e₂-j₂
    linear_combination e₄-j₄
  exact hG.hasDerivAt.congr_deriv he
end Penn
end Chambers.Portico
