import AscendDuneEstuary261
import AscendDuneWave261

open Set Filter
open scoped Topology
noncomputable section
namespace Chambers.Ascend.Dune
open Chambers.Affine
open Offset (Raw)
open Duets (Source Low)
open Bautin.Sky (Pure)
variable {p : Raw} {m : Plane} {f : Coeff} {x : Last.Row} {n : ℕ}


open Binest (Circle)
variable {u : Site} {K : Set Plane}

def Site.bank (u : Site) := Tests.down u.flip.raw
def Site.vmap (u : Site) : Matrix2 := ((u.N,0),(1,-1))

theorem Canvas.flipped (h : Canvas u) : Canvas u.flip := ⟨h.ver,h.hor⟩
theorem Canvas.bank (h : Canvas u) : Pushes u.vmap (u.l,0) u.emit u.bank.make := by
  have hn : u.N≠0 := (zero_lt_one.trans h.ver).ne'
  apply Binest.push_vel (by simp [Site.vmap,Affine.determinant,wedge,hn])
  intro z
  rw [Site.eval]
  ext <;> simp [Site.vmap,act,Site.bank,Raw.make,Tests.down,Site.raw,Site.flip,Site.a,Site.b,
    Site.M,Site.N,Site.e,Site.l,vel,hom] <;> field_simp [show u.1.2≠0 from hn];ring

theorem Canvas.low (h : Canvas u) (hb : u.b<0) (hv : Pure u.emit) (hm : east m)
    (ho : Circle u.emit m K) :
    (tr u.emit m<0 → (u.N+2)*(-u.b)<(u.N+u.N*u.M-2)*m.2^2) ∧
      (0<tr u.emit m → Tests.Clean (field u.emit) m ∧ Tests.Narrow (field u.emit) m) := by
  let p := u.bank
  let r := act u.vmap m+(u.l,0)
  have hz := ho.push h.bank
  have hy : r.2= -m.2 := by simp [r,Site.vmap,act]
  have ha : 0<r.2 := hy.symm ▸ neg_pos.mpr hm.2
  have hp : Pure p.make := Pure.pull h.bank.inverse hv
  have he := west (p:=p) h.flipped.left h.flipped.right (neg_neg_of_pos h.flipped.tilt) (neg_pos.mpr hb) hz.zero ha hz hp
  have ht : tr p.make r=tr u.emit m := (h.bank.eigenvalues m).1
  change (tr p.make r<0 → _) ∧ (0<tr p.make r → _) at he
  rw [ht] at he
  constructor
  · intro hs
    have hk := he.1 hs
    change (1+2*(1/u.N))*(-u.b)< -(-(1+u.M-2/u.N))*r.2^2 at hk
    rw [hy] at hk
    have hn := zero_lt_one.trans h.ver
    field_simp at hk
    linarith only [hk]
  intro hs
  obtain ⟨hg,hw⟩ := he.2 hs
  exact ⟨hg.clean.unpush h.bank,hw.unpush h.bank⟩
end Chambers.Ascend.Dune
