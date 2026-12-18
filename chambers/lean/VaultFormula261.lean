import VaultSign261
open Set
noncomputable section
namespace Chambers.Fence.Fact.Shape
open FourCycles.Confinement (freq)
open FourCycles.Focus.General (mode D4_formula)
open Offset (Raw)
variable {u : Shape}

def freq0 (u : Shape) := freq (field (u.F u.start)) M
def torque (u : Shape) := u.q+u.start-1-u.q*u.D*u.P
def lam (u : Shape) := u.d-2*u.c
def E (u : Shape) := -u.s-2
def X (u : Shape) := 1+u.s+u.P
def score (u : Shape) := u.lam*(1+u.D)*u.E +
  (u.lam*((1-u.q)*u.D-u.q)-u.c*(1+u.D))*u.X

theorem Shelter.freqpos (h : u.Shelter) : 0<u.freq0 := (Hopf.zeroTrace h.mark.trace h.mark.positive).wpos
theorem Shelter.freq2 (h : u.Shelter) : u.freq0^2=u.q*(1+u.D)*u.X := by
  rw [freq0,freq,field_det,Real.sq_sqrt h.mark.positive.le,F,dm]
  simp [quad,X]

theorem Shelter.mode (h : u.Shelter) : mode (field (u.F u.start)) M =
    ⟨u.q,(2*u.q+u.start-1)/u.freq0,u.torque/u.freq0^2,0,1,1/u.freq0⟩ := by
  let G := field (u.F u.start)
  have hr : FourCycles.Focus.General.R G M= -1 := by
    simp [FourCycles.Focus.General.R,G,field,F,curve,start,M,Raw.make,FourCycles.Poly.dx];ring
  have hk : FourCycles.Focus.General.K G M=u.freq0 := by
    simp [FourCycles.Focus.General.K,G,field,F,curve,M,Raw.make,FourCycles.Poly.dx,freq0]
  have hz := h.freqpos.ne'
  change FourCycles.Focus.General.mode G M=_
  unfold FourCycles.Focus.General.mode
  simp only [FourCycles.Focus.General.poly,FourCycles.Focus.General.wave,FourCycles.Focus.General.back,
    FourCycles.Focus.General.frame,hr,hk]
  simp [FourCycles.Focus.General.original,G,field,F,curve,Raw.make,torque]
  field_simp;ring_nf;simp

theorem Shelter.net (h : u.Shelter) : u.freq0^3*u.cubic=u.q*u.score := by
  have hw := h.freqpos.ne'
  calc
    _ = (2*u.q+u.start-1)*(u.q*u.freq0^2+u.torque)-u.freq0^2+2*u.torque := by
      rw [cubic,Hopf.first,h.mode,D4_formula]
      dsimp only;field_simp;ring
    _ = _ := by
      rw [h.freq2];unfold score torque start E lam c X d;ring
end Chambers.Fence.Fact.Shape
