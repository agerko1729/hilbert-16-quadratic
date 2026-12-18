import EllipticFrame261
import Mathlib.Algebra.Polynomial.Roots

/-! The return-chart test is polynomial along straight lines,
including the elliptic turn. Its exceptional values are finite
as soon as there is one nonzero test value. -/
open Set Filter Function
open scoped Topology
noncomputable section
namespace Chambers.Node.Elliptic
open Chambers.Affine
variable {a b : ℝ} {f g : Coeff}

def line (f g : Coeff) (t : ℝ) := (1-t) • f+t • g

theorem line_zero (f g : Coeff) : line f g 0=f := by simp [line]
theorem line_one (f g : Coeff) : line f g 1=g := by simp [line]
theorem line_hom (f g : Coeff) (t : ℝ) (p : Plane) (z : ℝ) :
    hom (line f g t) p z=(1-t) • hom f p z+t • hom g p z := by ext <;> simp [line,hom] <;> ring

theorem F_line (a b : ℝ) (f : Coeff) (t : ℝ) :
    F a b f t=line f (F a b f 1) t := by
  apply pair_inj;funext z
  rw [pairH,pairH,line_hom,F,F,SaddleForm.left_spec,SaddleForm.left_spec]
  ext <;> simp [act,M] <;> ring

theorem line_factor (h : Factored f a b) (k : Factored g a b) (t : ℝ) : Factored (line f g t) a b := by
  obtain ⟨u,v,h⟩ := h
  obtain ⟨r,s,k⟩ := k
  refine ⟨(1-t)*u+t*r,(1-t)*v+t*s,fun p => ?_⟩
  rw [show ang (line f g t) p=(1-t)*ang f p+t*ang g p by simp [ang,line_hom];ring,h,k]
  ring

private def Poly (u : ℝ → ℝ) := ∃ p : Polynomial ℝ, ∀ t, u t=p.eval t
namespace Poly
variable {u v : ℝ → ℝ}
private theorem const (a : ℝ) : Poly (fun _ => a) := ⟨.C a,by simp⟩
private theorem neg (h : Poly u) : Poly (fun t => -u t) :=
  ⟨-h.choose,by intro t;simp [h.choose_spec t]⟩
private theorem add (h : Poly u) (k : Poly v) : Poly (fun t => u t+v t) :=
  ⟨h.choose+k.choose,by intro t;simp [h.choose_spec t,k.choose_spec t]⟩
private theorem sub (h : Poly u) (k : Poly v) : Poly (fun t => u t-v t) :=
  ⟨h.choose-k.choose,by intro t;simp [h.choose_spec t,k.choose_spec t]⟩
private theorem mul (h : Poly u) (k : Poly v) : Poly (fun t => u t*v t) :=
  ⟨h.choose*k.choose,by intro t;simp [h.choose_spec t,k.choose_spec t]⟩
private theorem div (h : Poly u) (k : ℝ) : Poly (fun t => u t/k) :=
  ⟨h.choose*.C k⁻¹,by intro t;simp [div_eq_mul_inv,h.choose_spec t]⟩
private theorem sq (h : Poly u) : Poly (fun t => u t^2) :=
  ⟨h.choose^2,by intro t;simp [h.choose_spec t]⟩

private theorem finite (h : Poly u) {t : ℝ} (ht : u t≠0) : {t | u t=0}.Finite := by
  obtain ⟨p,hp⟩ := h
  by_contra hn
  have hh : {t : ℝ | p.eval t=(0:Polynomial ℝ).eval t}.Infinite := by
    rw [show u=p.eval by funext t;exact hp t] at hn
    simpa only [Polynomial.eval_zero,Set.Infinite] using hn
  rw [hp,Polynomial.eq_of_infinite_eval_eq _ _ hh,Polynomial.eval_zero] at ht
  exact ht rfl
end Poly

private def Vec (u : ℝ → Plane) := Poly (fun t => (u t).1) ∧ Poly (fun t => (u t).2)
private theorem polynomial (a : ℝ) (f g : Coeff) : Poly (fun t => code a (line f g t)) := by
  let w := line f g
  have hT : Poly (fun t => t) := ⟨.X,by simp⟩
  have h (i : Fin 12) : Poly (fun t => w t i) :=
    (((Poly.const 1).sub hT).mul (.const (f i))).add (hT.mul (.const (g i)))
  have hp : Vec (fun t => edge a (w t)) := ⟨(h 5).neg,(h 9).neg.div a⟩
  have hq : Vec (fun t => perp (edge a (w t))) := ⟨hp.2.neg,hp.1⟩
  have hraw (u : ℝ → Plane) (hu : Vec u) : Vec (fun t => rawV a (w t) (u t)) := by
    have he : Vec (fun t => hom (w t) (u t) 0) := by
      unfold Vec hom
      simp only [zero_pow (by decide : 2≠0),mul_zero,zero_add]
      exact ⟨(((h 3).mul hu.1.sq).add (((h 4).mul hu.1).mul hu.2)).add ((h 5).mul hu.2.sq),
        (((h 9).mul hu.1.sq).add (((h 10).mul hu.1).mul hu.2)).add ((h 11).mul hu.2.sq)⟩
    exact ⟨(hp.1.mul he.1).add (hp.2.mul he.2),(hp.2.neg.mul he.1).add (hp.1.mul he.2)⟩
  have ha := hraw _ hp
  have hb := hraw _ hq
  have hc := hraw (fun t => edge a (w t)+perp (edge a (w t))) ⟨hp.1.add hq.1,hp.2.add hq.2⟩
  have hu : Vec (fun t => midV a (w t)) := ⟨(hc.1.sub ha.1).sub hb.1,(hc.2.sub ha.2).sub hb.2⟩
  have hh := (Poly.const 2).mul ha.1
  exact ((hu.2.mul (hu.2.add ha.1)).mul (hu.2.add hh)).mul ((hu.1.mul hu.2).add (hb.2.mul (hu.2.sub hh)))

theorem finite_line {t : ℝ} (h : code a (line f g t)≠0) : {t | code a (line f g t)=0}.Finite :=
  (polynomial _ _ _).finite h

theorem finite_turn (h : code a f≠0) (b : ℝ) : {t | code a (F a b f t)=0}.Finite := by
  have he : {t | code a (F a b f t)=0}={t | code a (line f (F a b f 1) t)=0} := by
    ext t;change code a (F a b f t)=0 ↔ _;rw [F_line];rfl
  rw [he];exact finite_line (t:=0) (by rwa [line_zero])

end Chambers.Node.Elliptic
