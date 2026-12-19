import ReefFocal261
open Set Filter Function
open scoped Topology ContDiff
noncomputable section
namespace Chambers.Rock.Reef
open Offset (Raw)
variable {q B C d τ:ℝ}
open FourCycles.Confinement (Signed ZeroTrace HasRay LyapOrder)
variable {z:Space} {w:Site} {i:Kind}
namespace Zoom
open Chambers.Affine
variable {f:Coeff} {p:Raw} {m:Plane}
namespace Fit
variable (hl:Fit p m)
include hl
theorem meets (ha: -(1/2)<p.q) (hb:p.q<0) (hc:0<(Tests.chart p).score)
    (hd:0<det p.make m) (ht:tr p.make m=0) (hf:Hopf.first p.make m=0)
    (hh:0<p.B → 0<Hopf.second p.make m):
    ∃i:Kind,0<Hopf.second p.make m*i.s ∧ ∃ε>0,∀ᶠ u in 𝓝 (p.make,m),
      ∀ b:Raw,b.make=u.1 → Fit b u.2 → 0<tr u.1 u.2*i.s → u.1∈U →
        Lens.Little u.1 m ε → Lens.Meets u.1 i:=by
  let v:=read p.make m
  have he:=hl.focal ht hd
  have hp:Base.Clean v:=by
    refine ⟨ha,hb,div_pos hd (sq_pos_of_pos hl.x),?_,?_,he.1.symm.trans hf⟩
    · rw [hl.score];exact mul_pos hc (sq_pos_of_pos (div_pos hl.y hl.x))
    change tr p.make m/H m=0
    rw [ht,zero_div]
  obtain ⟨i,hi⟩:=hp.choose fun hv=>he.2 ▸ hh (pos_of_mul_pos_left ((div_pos_iff_of_pos_right hl.x).mp hv) hl.y.le)
  have hs:0<Hopf.second p.make m*i.s:=by
    have hh:=Domain.second hi
    rw [←hp.ready,hp.valid.works hp.nonflat,←he.2] at hh
    exact hh
  obtain ⟨ε,hε,hr⟩:=hp.cell hi
  let K (z:Coeff×Plane) (x:Plane):=act (M z.2) x+0
  have hk:ContinuousAt (fun z:(Coeff×Plane)×Plane=>K z.1 z.2) ((p.make,m),m):=by
    have ha:=hl.x.ne'
    have hb:=hl.y.ne'
    unfold K M H A act at *
    fun_prop (disch:=assumption)
  obtain ⟨δ,hδ,hk⟩:=Tie.radius hk hl.target hε
  refine ⟨i,hs,δ,hδ,?_⟩
  filter_upwards [hk,(hl.glimpse (f:=p.make)).eventually hr] with u hk hr b hu hw ht hh hz
  rw [←hu] at hr ht hh hz ⊢
  have hγ:=hw.label hh
  have htr:0<Base.t (read b.make u.2)*i.s:=by
    change 0<tr _ _/H _*i.s
    rw [div_mul_eq_mul_div]
    exact div_pos ht hw.x
  exact (hr htr hγ.target_mem (Tie.little hw.pushes (one_div_pos.mpr hw.x).ne' hk hz)).prepend hγ
end Fit
theorem reaches {f:Coeff} {m:Plane} {i:Kind} (hf:Lens.Meets f i) (ht:0<tr f m*i.s):
    Rest (Corners.clockwise f m):=by
  cases i <;> simp [Kind.s] at ht
  · left;simpa [Second,Corners.clockwise,reflect_twice,ht] using hf
  · right;left;simpa [Corners.clockwise,reflect_twice,ht] using hf
  right;right;simpa [Corners.clockwise,ht.not_gt] using hf
end Zoom
end Chambers.Rock.Reef