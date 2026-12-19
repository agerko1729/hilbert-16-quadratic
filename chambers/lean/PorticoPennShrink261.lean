import PorticoPennTrace261
open Set Filter Function
open scoped Topology ContDiff
noncomputable section
namespace Chambers.Portico
open Chambers.Affine Wheel
variable {f g:Coeff} {p q v w:Plane} {K:Set Plane} {x y t:ℝ}
namespace Penn
open Data (a b c d H R P score two)
variable {u z:Data} {r s K J l:ℝ}
def root (r t:ℝ):=Real.sqrt (1+t*(2-t)*r^2)
def factor (r t:ℝ):=r/root r t
def drain (r t:ℝ):=(1-t)*factor r t
lemma root_pos (ht:t∈Icc (0:ℝ) 1):0<1+t*(2-t)*r^2:=by
  have h:=ht.1;have h':0≤2-t:=by linarith only [ht.2]
  positivity
lemma positive (ht:t∈Icc (0:ℝ) 1):0<root r t:=Real.sqrt_pos.mpr (root_pos ht)
lemma square (ht:t∈Icc (0:ℝ) 1):(root r t)^2=1+t*(2-t)*r^2:=Real.sq_sqrt (root_pos ht).le
lemma steady (ht:t∈Icc (0:ℝ) 1):ContinuousAt (factor r) t:=by
  apply continuousAt_const.div _ (positive (r:=r) ht).ne'
  unfold root;fun_prop
lemma order (ht:t∈Icc (0:ℝ) 1) (hn:r≠s):factor r t≠factor s t:=by
  intro hh
  have ha:=positive (r:=r) ht
  have hb:=positive (r:=s) ht
  have hi: r*root s t=s*root r t:=(div_eq_div_iff ha.ne' hb.ne').mp hh
  have he:r^2=s^2:=by
    have hg:=congrArg (fun x:ℝ=>x^2) hi
    rw [mul_pow,mul_pow,square ht,square ht] at hg
    linear_combination hg
  have hk:root r t=root s t:=by unfold root;rw [he]
  rw [hk] at hi;exact hn (mul_right_cancel₀ hb.ne' hi)
lemma current (ht:t∈Ico (0:ℝ) 1):HasDerivAt (drain r) (W (1/(1-t)) (drain r t)) t:=by
  have h:t∈Icc (0:ℝ) 1:=⟨ht.1,ht.2.le⟩
  have hd:HasDerivAt (root r) ((1-t)*r^2/root r t) t:=by
    have hh:=(((((hasDerivAt_id' t).fun_mul ((hasDerivAt_id' t).const_sub 2)).mul_const (r^2)).const_add 1).sqrt (root_pos h).ne')
    apply hh.congr_deriv
    unfold root;ring
  have hn:root r t≠0:=(positive h).ne'
  have hc:1-t≠0:=(sub_pos.mpr ht.2).ne'
  apply (((hasDerivAt_id' t).const_sub 1).fun_mul ((hasDerivAt_const t r).fun_div hd hn)).congr_deriv
  unfold W drain factor;field_simp;ring
def make (K J r s:ℝ) (hk:K≠0) (hj:J<0):Trace:=⟨K,J,drain r,drain s,hk,hj⟩
lemma begin_dr (r:ℝ):drain r 0=r:=by simp [drain,factor,root]
lemma bends (hk:K≠0) (hj:J<0) (hr:0<r) (hs:s≠0) (hn:r≠s) (ht:t∈Ico (0:ℝ) 1):
    (make K J r s hk hj).Step t (1/(1-t)):=by
  have h:t∈Icc (0:ℝ) 1:=⟨ht.1,ht.2.le⟩
  have hc:=sub_pos.mpr ht.2
  exact ⟨one_div_pos.mpr hc,mul_pos hc (div_pos hr (positive h)),
    mul_ne_zero hc.ne' (div_ne_zero hs (positive h).ne'),
    fun he=>order h hn (mul_left_cancel₀ hc.ne' he),current ht,current ht⟩
lemma small (r:ℝ):Tendsto (drain r) (𝓝[<] 1) (𝓝 0):=by
  have hc:ContinuousAt (drain r) 1:=(continuousAt_const.sub continuousAt_id).mul (steady ⟨zero_le_one,le_rfl⟩)
  have he:drain r 1=0:=by simp [drain]
  exact he ▸ hc.tendsto.mono_left nhdsWithin_le_nhds
lemma little (hn:r≠s):Tendsto (fun t=>drain r t*N K (drain r t) (drain s t)) (𝓝[<] 1) (𝓝 0):=by
  have h:(1:ℝ)∈Icc 0 1:=⟨zero_le_one,le_rfl⟩
  have hd:ContinuousAt (fun t=>N K (factor r t) (factor s t)) 1:=
    (continuousAt_const.mul (steady h)).div ((steady h).sub (steady h)) (sub_ne_zero.mpr (order h hn))
  have he:∀ᶠt in 𝓝[<] (1:ℝ),N K (factor r t) (factor s t)=N K (drain r t) (drain s t):=by
    filter_upwards [eventually_mem_nhdsWithin] with t ht
    have hh:= (sub_pos.mpr (show t<1 from ht)).ne'
    unfold N drain;rw [←mul_sub,mul_left_comm K,mul_div_mul_left _ _ hh]
  simpa only [zero_mul] using (small r).mul ((hd.tendsto.mono_left nhdsWithin_le_nhds).congr' he)
end Penn
end Chambers.Portico
