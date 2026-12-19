import HingeOreMine261
open Set Filter Function
open scoped Topology ContDiff
noncomputable section
namespace Chambers.Hinge
open Chambers.Affine
open Offset (Raw)
variable {f g:Coeff} {m z w u v a b:Plane} {M:Matrix2} {p:Raw} {x y r:ℝ}
variable {d t s k h:ℝ}
variable {R ε:ℝ} {P:ℝ→Coeff} {a b:Coeff}
open Skies.Median.Haven (Bare)
namespace Ore
variable {A B D W N:ℝ}
variable {e q i j:ℝ} {u v:ℝ×ℝ}

theorem lift {X Y:Type*} [TopologicalSpace X] [TopologicalSpace Y] {S:Set (X×Y)}
    (ho:IsOpen S) (hp:IsPreconnected (Prod.fst '' S)) (hf:∀x,IsPreconnected {y|(x,y)∈S}):IsPreconnected S:=by
  intro u v hu hv hc ha hb
  let proj (u:Set (X×Y)):=Prod.fst '' (S∩u)
  have op(w:Set (X×Y)) (hw:IsOpen w):IsOpen (proj w):=isOpenMap_fst _ (ho.inter hw)
  have ne(w:Set (X×Y)) (hw:(S∩w).Nonempty):((Prod.fst '' S)∩proj w).Nonempty:=by
    obtain ⟨p,hs,hq⟩:=hw;exact ⟨p.1,⟨p,hs,rfl⟩,p,⟨hs,hq⟩,rfl⟩
  have cov:Prod.fst '' S⊆proj u ∪proj v:=by
    rintro x ⟨p,hs,rfl⟩
    rcases hc hs with he|he
    · exact Or.inl ⟨p,⟨hs,he⟩,rfl⟩
    exact Or.inr ⟨p,⟨hs,he⟩,rfl⟩
  obtain ⟨x,_,hh,hj⟩:=hp _ _ (op u hu) (op v hv) cov (ne u ha) (ne v hb)
  let I:Y→X×Y:=fun y=>(x,y)
  have hI:Continuous I:=continuous_const.prodMk continuous_id
  have nj (w:Set (X×Y)) (he:x∈proj w):({y|(x,y)∈S}∩I ⁻¹' w).Nonempty:=by
    obtain ⟨⟨z,y⟩,hv,rfl⟩:=he;exact ⟨y,hv⟩
  obtain ⟨y,hy,hz⟩:=hf x _ _ (hu.preimage hI) (hv.preimage hI) (fun _ he=>hc he) (nj u hh) (nj v hj)
  exact ⟨(x,y),hy,hz⟩
theorem mixed {a b X Y:ℝ} (ha:0≤a) (hb:0≤b) (ht:a+b=1) (h:0<X) (k:0<Y):0<a*X+b*Y:=by
  rcases ha.eq_or_lt with rfl|ha
  · simpa [show b=1 by simpa using ht] using k
  exact add_pos_of_pos_of_nonneg (mul_pos ha h) (mul_nonneg hb k.le)
theorem band_convex (e A W:ℝ):Convex ℝ (band e A W):=by
  rintro ⟨i,j⟩ ⟨hi,hj,hc,hl,hn⟩ ⟨u,v⟩ ⟨hu,hv,gc,gl,gn⟩ a b ha hb ht
  refine ⟨mixed ha hb ht hi hu,mixed ha hb ht hj hv,?_,?_,?_⟩
  · change 0<c e A W (a*i+b*u) (a*j+b*v)
    have he:=mixed ha hb ht hc gc
    unfold c at he ⊢
    linarith only [he,congrArg (fun x=>x*((1-W)*A^2)) ht]
  · change 0<l e A W (a*i+b*u) (a*j+b*v)
    have he:=mixed ha hb ht hl gl
    unfold l at he ⊢
    linarith only [he]
  change 0<n e A (a*i+b*u) (a*j+b*v)
  have he:=mixed ha hb ht hn gn
  unfold n at he ⊢
  linarith only [he,congrArg (fun x=>x*(1+A)) ht]
theorem fibers (e:ℝ) (x:ℝ×ℝ):IsPreconnected {y|(x,y)∈mine e}:=
  (show Convex ℝ {y|(x,y)∈mine e} from fun _ hy _ hz _ _ ha hb ht=>
    ⟨hy.1,hy.2.1,band_convex _ _ _ hy.2.2 hz.2.2 ha hb ht⟩).isPreconnected

end Ore

end Chambers.Hinge
