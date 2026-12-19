import SkiesHavenRecover261
open Set Filter
open scoped Topology
noncomputable section
namespace Chambers.Skies.Median.Pole.Shore
open Chambers.Affine Trine
open FourCycles (Params)
variable {w:Data} {p:Pole w} (h:p.Shore)
include h
open Haven
theorem initial_z (ho:p.σ=1):h.deck.z h.par=p.z:=by rw [Deck.z,h.initial_L ho];exact p.t_eq h.h
theorem initial_j (ho:p.σ=1):h.deck.j h.par=p.j:=by
  rw [Deck.j,h.initial_L ho,h.initial_z ho];simp [deck,l]
theorem initial_D (ho:p.σ=1):h.deck.D h.par=w.D:=by
  rw [Deck.D,h.initial_H ho,h.initial_J ho];simp [deck,J]
theorem initial_A (ho:p.σ=1):h.deck.A h.par=w.k*p.H+w.D:=by
  rw [Deck.A,h.initial_H ho,h.initial_D ho];rfl
theorem initial_M (ho:p.σ=1):h.deck.M h.par=p.M:=by
  rw [Deck.M,h.initial_j ho,h.initial_z ho,M,ho,one_mul];rfl
theorem initial_shift (ho:p.σ=1):h.deck.shift h.par=p.off:=by
  rw [Deck.shift,h.initial_H ho,h.initial_A ho,off,ho,one_mul]
theorem initial_map (ho:p.σ=1):h.deck.map h.par=p.map:=by
  unfold Deck.map
  rw [h.initial_M ho,h.initial_shift ho];rfl
theorem initial_field (ho:p.σ=1):(h.deck.invert h.par).make=w.f:=by
  have he:=h.deck.posture h.par (h.initial_pos ho).ne'
  rw [h.initial_M ho,h.initial_shift ho,h.initial_raw ho] at he
  exact he.inverse.unique (p.frame h.h).inverse
theorem initial_shear (ho:p.σ=1):h.deck.left*h.deck.L h.par=w.m:=by
  have he:=congrArg (fun f:Coeff=>f 4) (h.initial_field ho)
  rw [h.h.shear] at he
  exact he
end Chambers.Skies.Median.Pole.Shore