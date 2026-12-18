import CrowdInjectSpot261
/-! Lower the source trace while keeping the actual
saddle trace fixed. The real-direction line through the
saddle and the off-axis equilibrium line support a disk. -/
open Set Filter
open scoped Topology
noncomputable section
namespace Chambers.Fence.Crowd.Inject
open Chambers.Affine Wheel SecPair.Base
variable {P : SecPair.Base} {c t : ℝ} {K : Set Plane}

def Marked (f : Coeff) := ∃K,(field f).PeriodicOrbit K ∧ FourCycles.Surrounds K 0

theorem kept (w : Lobe P) (hc : 0<c) (ht : (1+P.u)*c<2) :
    Marked (boost P c) ↔ rate P c 0∈(lifted w c).path.seen := by
  let g:=(next P c).F (rate P c 0)
  let a:=(transfer w hc).conjugacy
  let q:=clockChange g _ (gain_cost w hc).ne'
  have ha : a.map 0=0 := by change act _ 0+0=0;simp [act_zero]
  constructor
  · rintro ⟨G,hg,hm⟩
    have hh := q.symm.periodic (a.periodic hg)
    have hu := FourCycles.Conjugacy.surrounds_map q.symm.map (FourCycles.Conjugacy.surrounds_map a.map hm)
    rw [ha] at hu
    obtain ⟨y,hy⟩ := (lifted w c).path.crossing (active w hc ht) hh hu
    exact ⟨y,_,hy⟩
  rintro ⟨x,G,b⟩
  have hG := a.symm.periodic (q.periodic b.periodic)
  have hm := FourCycles.Conjugacy.surrounds_map a.symm.map (FourCycles.Conjugacy.surrounds_map q.map b.marked)
  have hi : a.symm.map (q.map 0)=0 := a.map.symm_apply_eq.mpr ha.symm
  rw [hi] at hm
  exact ⟨_,hG,hm⟩

theorem finite (w : Lobe P) (hc : 0<c) : (zeros (boost P c)).Finite := by
  let g:=(next P c).F (rate P c 0)
  let a:=transfer w hc
  let m:=a.conjugacy.map
  have hg : (zeros g).Finite := Zeros.finite (leading_of_good_infinity ((lifted w c).infinity _).1) ((lifted w c).unfolds _)
  refine (hg.image m.symm).subset ?_
  intro z hz
  have he := a.forward z
  rw [show vel (boost P c) z=0 from hz,act_zero,vel,smul_hom] at he
  exact ⟨m z,(smul_eq_zero.mp he).resolve_left (gain_cost w hc).ne',m.symm_apply_apply z⟩

theorem rotor (w : Lobe P) (hc : 0<c) (ht : (1+P.u)*c<2) : Rotor (boost P c) := by
  have h : Node.Focus (jac (boost P c) 0) := by
    rw [Node.Focus,trace_jac,determinant_jac,(traces ..).1,(traces ..).2.1]
    nlinarith only [ht,mul_pos (add_pos one_pos w.up) hc]
  refine ⟨by simp [vel,hom,boost],fun _ hp=>pos_of_mul_pos_right (h.sign hp) ?_⟩
  simp [jac,boost]
theorem supports (w : Lobe P) (hr : 0<P.r) (hl : 0<land P c)
    (g : Guard (boost P c) K) (r : RegularRim (boost P c) K) :
    ∀ p∈closure (inner K),0<factor P p ∧ 0<SpinL.ht 1 P.r p := by
  have he : raised P c 0=boost P c := by simp [raised,B,show (((1,0),(0,1)):Matrix2)=Id2 from rfl,Node.left_id]
  have ht : tangent P 0≠0 := by simp [tangent,rail,hr.ne']
  have ha := support w ht (he.symm ▸ g) (he.symm ▸ r)
  have h : SpinL.clear (boost P c) K 1 P.r := by
    intro p hp he
    have hv : p.1=1+P.r*p.2 := by unfold SpinL.ht at he;linarith only [he]
    have hn : p≠0 := by intro hz;simp [hz] at hv
    have hy : p.2≠0 := by
      intro h
      exact spin_move (r.strict g hp hn) (by simp [vel,hom,boost,hv,h])
    rw [show wedge (vel (boost P c) p) (P.r,1)= -(land P c)*p.2 by
      simp [vel,hom,boost,wedge,land,landing,d,hv];rw [vval P];ring]
    exact mul_ne_zero (neg_ne_zero.mpr hl.ne') hy
  exact fun p hp=>⟨ha p hp,h.support one_ne_zero g p hp⟩

def slide (P : SecPair.Base) (t : ℝ) := make (P.x+(1+P.u)*t) P.u P.r P.a
theorem slide_a (P : SecPair.Base) (t : ℝ) : (slide P t).a=P.a := make_a ..
theorem slide_u (P : SecPair.Base) (t : ℝ) : (slide P t).u=P.u := rfl
theorem slide_r (P : SecPair.Base) (t : ℝ) : (slide P t).r=P.r := rfl
theorem slide_x (P : SecPair.Base) (t : ℝ) : (slide P t).x=P.x+(1+P.u)*t := rfl
theorem slide_d (P : SecPair.Base) (t : ℝ) : (slide P t).d=P.d+(1+P.u)*t := by
  unfold d;rw [slide_r,slide_x];ring
theorem slide_vel (P : SecPair.Base) (t c : ℝ) (p : Plane) :
    vel (boost (slide P t) (c-t)) p=vel (boost P c) p-(0,(1+P.u)*t*p.2*SpinL.ht 1 P.r p) := by
  ext <;> simp [vel,hom,boost,SpinL.ht,slide_d,slide_a,slide_u,slide_r]
  rw [vval (slide P t),slide_a,slide_u,slide_x,slide_r,vval P];ring

theorem moved (w : Lobe P) (hc : 0<c) (ht : (1+P.u)*c<2)
    (hr : 0<P.r) (hl : 0<land P c) (h : Marked (boost P c))
    (hs : t∈Ico 0 c) (k : Lobe (slide P t)) : Marked (boost (slide P t) (c-t)) := by
  obtain ⟨G,hG,hm⟩ := h
  have h₀ := traces P c
  have b := periodic_guard (rotor w hc ht) (h₀.2.1.symm ▸ one_pos) hG hm
  have r := RegularRim.of_orbit hG
  have hx := supports w hr hl b r
  let f:=boost (slide P t) (c-t)
  have hv := slide_vel P t c
  have hh : Comparison f (boost P c) G := by
    intro p hp
    rw [show vel f p=_ from hv p,show wedge (vel (boost P c) p) (vel (boost P c) p-
      (0,(1+P.u)*t*p.2*SpinL.ht 1 P.r p)) = (1+P.u)*t*p.2^2*SpinL.ht 1 P.r p*factor P p by
          simp [wedge,component];ring]
    obtain ⟨ha,hb⟩ := hx p hp
    have hz := w.up
    have hu := hs.1
    positivity
  have he : ∀p∈closure (inner G),vel f p=0 → p=0 := by
    intro p hp hz
    by_contra hn
    have h₁ := hv p
    rw [show vel (boost (slide P t) (c-t)) p=0 from hz] at h₁
    have h₂ := congrArg Prod.fst h₁.symm
    have hy : p.2=0 := by simpa [component,(hx p hp).1.ne'] using h₂
    apply spin_move (r.strict b hp hn)
    simpa [hy,show ((0,0):Plane)=0 from rfl] using h₁.symm
  have hq := traces (slide P t) (c-t)
  have hs' := sub_pos.mpr hs.2
  obtain ⟨J,hj,hM,_⟩ := b.produces (h₀.1.symm ▸ mul_pos (add_pos one_pos w.up) hc)
    ⟨by simp [vel,hom,boost,f],hq.2.1.symm ▸ one_pos,hq.1.symm ▸ mul_pos (add_pos one_pos k.up) hs'⟩
    hh r (finite k hs') he
  exact ⟨J,hj,hM⟩
end Chambers.Fence.Crowd.Inject
