import DuneFirDrive261
open Set Filter
open scoped Topology ContDiff
noncomputable section
namespace Chambers.Ascend.Dune.Glade.Fir
open FourCycles (Params)
open FourCycles.One.Stable (Cross)
open Bautin (model)
open Bautin.Sky (Flight Roof Mismatch)
local notation "ChartZ" => Shelf.Site
local notation "param" => Shelf.form
local notation "codeP" => Shelf.code
local notation "Δ" => Duets.D
local notation "idx" => FourCycles.One.index
variable {p c:Params} {f:Coeff} {m z:Plane} {x y t L s a b:ℝ} {v:ChartZ}
open Arch (chart point port)
open Arch.Twig.Tie (Eligible)

theorem room (h:Sun p) (x:ℝ):Shelf.room p x=p.k*(port p-x):=by
  unfold Shelf.room port;rw [mul_sub,mul_div_cancel₀ _ h.k_pos.ne']
theorem contained (h:Sun p) (ha:0<gapD p a) (ht:p.θ<0) (he:a≤port p):Good (rail p a):=by
  have hl:=Arch.lane h (above h ha) (positive h ht ha) ht
  have hu:0≤Stream.lo (rail p a):=by
    change 0≤(1+p.q)*a-p.k
    unfold gapD at ha
    linarith only [ha,above h ha]
  have hv:0≤Shelf.room p a:=by rw [room h];exact mul_nonneg h.k_pos.le (sub_nonneg.mpr he)
  exact hl.bay (hl.front hu) (hl.rear hv)
theorem paid (h:High p) (ha:0<gapD p a) (hv:a≤p.A):a*p.β≤p.A*B p a:=by
  have hx:=above h.toSun ha
  have he:(rail p p.A).β=p.β:=by rw [h.self]
  rw [rail,(Arch.zeros h.toSun h.pos).2] at he
  have hu:0<gapD p p.A:=sub_pos.mpr h.tail
  have hm:a*(1+p.A)≤p.A*(1+a):=by linarith only [hv]
  have hn:(1+p.A)*gapD p a≤(1+a)*gapD p p.A:=by
    unfold gapD Params.k;linarith only [hv]
  have hr:=mul_le_mul hm hn (mul_nonneg (by linarith only [h.pos]) ha.le)
    (mul_nonneg h.pos.le (by positivity))
  rw [←he,B,B,←mul_div_assoc,←mul_div_assoc,div_le_div_iff₀ hu ha]
  linarith only [mul_le_mul_of_nonneg_left hr (mul_pos_of_neg_of_neg (neg_neg_of_pos h.k_pos) h.angle).le]

theorem rear_cut (h:Sun p) (ha:a≤p.A) (hy:y∈Ico (-1:ℝ) 0):
    p.A*Stream.P (rail p a) y≤a*Stream.P p y:=by
  have hz:p.C+(1+p.q)*p.t^2/y≤0:=add_nonpos h.down.le
    (div_nonpos_of_nonneg_of_nonpos (by have:=h.left;positivity) hy.2.le)
  have he:p.A*Stream.P (rail p a) y-a*Stream.P p y=(1+y)*(p.A-a)*(p.C+(1+p.q)*p.t^2/y):=by
    unfold Stream.P Rock.L
    simp only [rail,point,chart,Shelf.form,Params.t]
    field_simp [hy.2.ne];ring
  rw [←sub_nonpos,he]
  exact mul_nonpos_of_nonneg_of_nonpos (mul_nonneg (by linarith only [hy.1]) (sub_nonneg.mpr ha)) hz
theorem descending (h:High p) (ha:0<gapD p a) (hv:a≤p.A):Good (rail p a):=by
  have hx:=above h.toSun ha
  have hz:=Arch.zeros (b:=B p a) h.toSun hx
  have hw:=positive h.toSun h.angle ha
  apply Arch.bank (Arch.lane h.toSun hx hw h.angle) hz.1
  intro y hy hn
  rw [hz.2]
  rcases hn.lt_or_gt with he|he
  · have hh:=rear_cut h.toSun hv ⟨hy.1,he⟩
    have hr:=Arch.ramp h.toGood h.pole ⟨hy.1,(he.trans h.pos).le⟩ hn
    exact lt_of_mul_lt_mul_left (hh.trans_lt ((mul_lt_mul_of_pos_left hr hx).trans_le (paid h ha hv))) h.pos.le
  have hu:0≤Stream.lo (rail p a):=by
    change 0≤(1+p.q)*a-p.k
    unfold gapD at ha;linarith only [hx,ha]
  exact (mul_neg_of_pos_of_neg (add_pos zero_lt_one he)
    ((Stream.front (Arch.sun h.toSun hx) hu he).trans_lt h.angle)).trans hw
end Chambers.Ascend.Dune.Glade.Fir