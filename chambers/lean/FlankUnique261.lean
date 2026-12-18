import FlankAbove261
import FlankBelow261
import DuplexNarrow261

/-! An equilibrium between the two damping zeros excludes a multiple nest.
    Strict inequalities of slopes suffice even for zero secondary residue. -/
open Set
noncomputable section
namespace ChamberInputs.Flank
open FourCycles
variable {p : DoubleParams} {m n : Plane}
theorem middle (hp : p.regular) (hn : p.field.eval n=0) (hh : 0<n.2) (ht : 0<p.field.trace n) :
    n.2∈Ioo 1 p.K :=
  ⟨lt_of_not_ge (fun e => ht.not_ge (Other.nonpos hp hn hh (.inl e))),
    lt_of_not_ge (fun e => ht.not_ge (Other.nonpos hp hn hh (.inr e)))⟩
theorem signC (hp : p.regular) (hl : p.L < -1/(4*(1+2*p.q)^2)) : (1-p.q)*p.C<0 := by
  have hn := hp.2.2.2.2
  have he : p.L-(-1/(4*(1+2*p.q)^2))=(1-p.q)*p.C+1/4 := by
    unfold DoubleParams.L
    generalize h : 1+2*p.q = a at hn ⊢
    field_simp
    rw [←h];ring
  linarith only [he,hl]
theorem unique (hp : p.regular) (hq : p.q<0 ∨ 1<p.q) (hl : p.L < -1/(4*(1+2*p.q)^2))
    (he : p.field.eval m=0) (hy : 0<m.2) (ht : p.field.trace m≠0)
    (hn : p.field.eval n=0) (hx : 0<n.2) (hn' : 0<p.field.trace n) :
    (p.field.nest m).Subsingleton := by
  by_contra h
  have hv := (one_double_multiple hp hq hl hy ht h).2
  apply h
  apply p.unique_of_sign hp hy 1
  intro g _
  rw [one_mul]
  rcases hv with ⟨hq,hk,hu,_⟩|⟨hq,hk,_,hu⟩
  · have hC := neg_of_mul_neg_right (signC hp hl) (show 0≤1-p.q by linarith only [hq])
    exact above g hp hq hC hk (middle hp hn hx hn') hu (real_root hn hx) (real_root he hy)
  have hC := pos_of_mul_neg_right (signC hp hl) (sub_nonpos.mpr hq.le)
  exact below g hp hq hC hk (middle hp hn hx hn') hu (real_root hn hx) (real_root he hy)
end ChamberInputs.Flank
