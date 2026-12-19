import HingePierBell261
open Set Filter Function
open scoped Topology ContDiff
noncomputable section
namespace Chambers.Hinge
open Affine
open Ore.Gust (Vec raw power)
namespace Pier
variable {f g:Coeff} {m z w u v:Plane} {M N:Matrix2} {p q:Vec} {s t:ℝ}
open FourCycles Confinement One.Stable
open Ascend (hits)
variable {n:ℕ∞} {a b x y r:ℝ}

def Credit (f:Coeff) (m:Plane) (n:ℕ∞) (s:ℝ):=∀ᶠv in 𝓝 (f,m),
  vel v.1 v.2=0→tr v.1 v.2*s<0→n≤(sizes v.1 v.2).2
theorem Credit.pull (h:Pushes M u f g) (he:Credit g (act M m+u) n s):Credit f m n s:=by
  have hc:Continuous (fun q:Coeff×Plane=>(change M u q.1,act M q.2+u)):=by
    refine (change_cont continuous_const continuous_const continuous_fst (fun _=>h.nonsingular)).prodMk ?_
    unfold act;fun_prop
  rw [h.unique (change_spec M u f h.nonsingular)] at he
  filter_upwards [(hc.tendsto (f,m)).eventually he] with q hq hz ht
  have hh:=change_spec M u q.1 h.nonsingular
  rw [hh.sizes_eq q.2]
  exact hq (zero_push hh hz) (by rw [(hh.eigenvalues q.2).1];exact ht)
theorem Credit.push (he:Credit f m n s) (h:Pushes M u f g):Credit g (act M m+u) n s:=by
  apply pull h.inverse
  rw [act_add,inv_act _ _ h.nonsingular,add_neg_cancel_right]
  exact he
theorem Credit.scale (he:Credit f m n 1) (hs:s≠0):Credit (s • f) m n s⁻¹:=by
  have hc:Continuous (fun q:Coeff×Plane=>(s⁻¹ • q.1,q.2)):=by fun_prop
  have hh:Credit (s⁻¹ • s • f) m n 1:=by rwa [inv_smul_smul₀ hs]
  filter_upwards [(hc.tendsto (s • f,m)).eventually hh] with q hq hz ht
  rw [sizes_scale (inv_ne_zero hs)]
  exact hq (zero_smul hz _) (by rw [mul_one,smul_tr,mul_comm];exact ht)
theorem Credit.clean (h:Credit f m n s) (hs:0<s):Credit f m n 1:=by
  filter_upwards [h] with q hh he ht
  exact hh he (mul_neg_of_neg_of_pos (by simpa using ht) hs)
theorem bound (z:Corners.Room f m) (ht:tr f m≠0):(hits (field f) m).encard≤((field f).nest m).encard:=by
  let F:=field f
  have hg:=(field_eval ..).trans z.zero
  classical
  have hex (x : ℝ) : ∃ Γ : Orbit, x∈hits F m → Γ∈F.nest m ∧ Γ∩markRay m={launch m x} := by
    by_cases hx : x∈hits F m
    · obtain ⟨Γ,he,hp⟩ := hx.1.orbit hg (sub_eq_zero.mp hx.2)
      exact ⟨Γ,fun _=>⟨cycle z ht hp.periodic,he⟩⟩
    exact ⟨∅,fun h => (hx h).elim⟩
  choose Γ hΓ using hex
  apply Set.encard_le_encard_of_injOn (f := Γ) (fun x hx => (hΓ x hx).1)
  intro x hx y hy he
  have hh := (hΓ x hx).2
  rw [he,(hΓ y hy).2] at hh
  exact launch_injective m (singleton_injective hh.symm)




end Pier

end Chambers.Hinge
