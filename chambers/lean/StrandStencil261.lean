import StrandMarch261

/-! Positive transverse gaps on a saddle
    strip have controlled growth. -/
open Set Filter Function
open scoped Topology ContDiff
noncomputable section
namespace Chambers.Strand.March
open Chambers.Lift
variable {T L:ℝ} {a g:ℝ→ℝ}
def Solves (g a:ℝ→ℝ) (T:ℝ):=∀ t∈Icc 0 T,HasDerivAt g (a t*g t) t
theorem Solves.minor (h:Solves g a T) (hT:0≤T) (hmin:∀ t∈Icc 0 T,L≤a t) (hg:∀ t∈Icc 0 T,0≤g t):
    Real.exp (L*T)*g 0≤g T:=by
  let G(t:ℝ):=Real.exp (-L*t)*g t
  have hd(t:ℝ) (ht:t∈Icc 0 T):HasDerivAt G (Real.exp (-L*t)*((a t-L)*g t)) t:=by
    refine (((hasDerivAt_id' t).const_mul (-L)).exp.fun_mul (h t ht)).congr_deriv ?_
    ring
  have hm:MonotoneOn G (Icc 0 T):=monotoneOn_of_deriv_nonneg (convex_Icc _ _)
    (fun t ht=>(hd t ht).continuousAt.continuousWithinAt)
    (fun t ht=>(hd t (interior_subset ht)).differentiableAt.differentiableWithinAt)
    (fun t ht=>by rw [(hd t (interior_subset ht)).deriv]
                  exact mul_nonneg (Real.exp_pos _).le (mul_nonneg (sub_nonneg.mpr (hmin t (interior_subset ht))) (hg t (interior_subset ht))))
  have he:=hm (left_mem_Icc.mpr hT) (right_mem_Icc.mpr hT) hT
  simp only [G,mul_zero,Real.exp_zero,inv_one,one_mul,neg_mul,Real.exp_neg] at he
  exact (le_inv_mul_iff₀ (Real.exp_pos _)).mp he
theorem Solves.down (h:Solves g a T) (hT:0≤T) (hmax:∀ t∈Icc 0 T,a t≤0) (hg:∀ t∈Icc 0 T,0≤g t):
    g T≤g 0:=by
  have hm:AntitoneOn g (Icc 0 T):=antitoneOn_of_deriv_nonpos (convex_Icc _ _)
    (fun t ht=>(h t ht).continuousAt.continuousWithinAt)
    (fun t ht=>(h t (interior_subset ht)).differentiableAt.differentiableWithinAt)
    (fun t ht=>by rw [(h t (interior_subset ht)).deriv]
                  exact mul_nonpos_of_nonpos_of_nonneg (hmax t (interior_subset ht)) (hg t (interior_subset ht)))
  exact hm (left_mem_Icc.mpr hT) (right_mem_Icc.mpr hT) hT
theorem Solves.product {b k:ℝ→ℝ} (h:Solves g a T) (i:Solves k b T):Solves (g*k) (a+b) T:=by
  intro t ht;refine ((h t ht).mul (i t ht)).congr_deriv ?_;dsimp;ring

structure Strip where
  D:Plane→ℝ
  E:Plane→ℝ
  a:Plane→ℝ
  b:Plane→ℝ
  low:ℝ
  high:ℝ
  κ:ℝ
  N:ℝ

namespace Strip
variable (s:Strip) {x:Plane}
def body:= {x | x.2∈Icc s.low s.high ∧ 0≤s.D x ∧ 0≤s.E x}
def inside:= {x | x.2∈Ioo s.low s.high ∧ 0<s.D x ∧ 0<s.E x}
structure Sound (f:Coeff) : Prop where
  pos:0<s.κ
  smooth:∀ x,x.2∈Icc s.low s.high → ContinuousAt s.D x ∧ ContinuousAt s.E x
  tight:∀ x∈s.body,x.2=s.high → s.D x=0
  bound:∀ x∈s.body,s.E x≤s.N ∧ -s.N≤s.a x ∧ s.a x≤0 ∧ s.κ≤s.b x
  slopes:∀ x t,go f x t∈s.body →
    HasDerivAt (s.D ∘ go f x) (s.a (go f x t)*s.D (go f x t)) t ∧
    HasDerivAt (s.E ∘ go f x) (s.b (go f x t)*s.E (go f x t)) t
theorem nested:s.inside⊆s.body:=fun _ h=>⟨Ioo_subset_Icc_self h.1,h.2.1.le,h.2.2.le⟩
variable {s} {f:Coeff}
namespace Sound
variable (h:Sound s f)
include h
theorem open_inside:IsOpen s.inside:=by
  apply isOpen_iff_mem_nhds.mpr
  intro x hx
  have hp:=h.smooth x (s.nested hx).1
  exact (continuousAt_snd.eventually_mem (isOpen_Ioo.mem_nhds hx.1)).and
    ((hp.1.eventually_const_lt hx.2.1).and (hp.2.eventually_const_lt hx.2.2))
theorem closed:IsClosed s.body:=by
  have hz:IsClosed {x:Plane|x.2∈Icc s.low s.high}:=isClosed_Icc.preimage continuous_snd
  have ht:IsClosed {x:Plane|x.2∈Icc s.low s.high ∧ 0≤s.D x}:=
    hz.isClosed_le continuousOn_const (fun x hx=>(h.smooth _ hx).1.continuousWithinAt)
  have hw:=ht.isClosed_le (f:=fun _=>(0:ℝ)) (g:=s.E) continuousOn_const
    (fun x hx=>(h.smooth _ hx.1).2.continuousWithinAt)
  simpa only [body,mem_ofPred_eq,and_assoc] using hw

variable (hT:0≤T) (hs:∀ t∈Icc 0 T,go f x t∈s.body)
include hs
theorem left:Solves (s.D ∘ go f x) (s.a ∘ go f x) T:=fun t ht=>(h.slopes _ _ (hs t ht)).1
theorem right:Solves (s.E ∘ go f x) (s.b ∘ go f x) T:=fun t ht=>(h.slopes _ _ (hs t ht)).2
include hT
theorem upper:s.D (go f x T)≤s.D x:=by
  simpa only [comp_apply,zero] using (h.left hs).down hT (fun t ht=>(h.bound _ (hs t ht)).2.2.1)
    (fun t ht=>(hs t ht).2.1)
theorem lower:Real.exp (-s.N*T)*s.D x≤s.D (go f x T):=by
  simpa only [comp_apply,zero] using (h.left hs).minor hT (fun t ht=>(h.bound _ (hs t ht)).2.1)
    (fun t ht=>(hs t ht).2.1)
theorem grows:Real.exp (s.κ*T)*s.E x≤s.E (go f x T):=by
  simpa only [comp_apply,zero] using (h.right hs).minor hT (fun t ht=>(h.bound _ (hs t ht)).2.2.2)
    (fun t ht=>(hs t ht).2.2)
end Sound
end Strip
end Chambers.Strand.March