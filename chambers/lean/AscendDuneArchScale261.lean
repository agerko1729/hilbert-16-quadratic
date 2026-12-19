import AscendDuneArchGuard261

open Set Filter
open scoped Topology
noncomputable section
namespace Chambers.Ascend.Dune
open Chambers.Affine
open Offset (Raw)
open Duets (Source Low)
open Bautin.Sky (Pure)
variable {p : Raw} {m : Plane} {f : Coeff} {x : Last.Row} {n : ℕ}

open FourCycles (Params)
open Bautin (model)
open Skies.Median (Access)
variable {c:Params} {z:Plane} {b:Bool} {x y : ℝ}
local notation "param" => Shelf.form
local notation "codeP" => Shelf.code
open FourCycles.One.Stable (Cross)
open Bautin.Sky (Flight Roof)
local notation "Δ" => Duets.D
namespace Arch
open Bautin.Sky (g off dip railA railB bendK res)
open Bautin.Sky.Pull (Rm Ry RV QV Qy Q_D R_D)
open Bautin.Sky.Press (V factor G K H Hm Hy shape tilt)
open FourCycles.Variation (κ b₀ lam)
open Dune.Stream (lo hi)
variable {p:Params} {s t:ℝ}

open FourCycles (Params)
open Channel (Drag Hitch)
open Bautin.Sky (Mismatch)
variable {v:Shelf.Site}

open FourCycles.One (largeRadius index)
variable {a b:ℝ}

def scale (p:Params) (a:ℝ):=point p a (a/p.A*p.β)
theorem scale_reg (p:Params) : Continuous (fun a=>codeP (scale p a)):=by
  simp only [scale,recorded];unfold chart;fun_prop
theorem scaled (h:Rest p):scale p p.A=p:=by rw [scale,div_self h.toSun.pos.ne',one_mul,self h]
theorem P_scale (h:Sun p) (hy:y∈Ico (-1:ℝ) 0) (ha:a≤p.A):
    Stream.P (scale p a) y≤a/p.A*Stream.P p y:=by
  have hg:=h.pos
  have ho:=h.left
  have hn:=hy.2.ne
  have he:Stream.P (scale p a) y-a/p.A*Stream.P p y=
      (1+y)*(1-a/p.A)*(p.C+p.t^2*(1+p.q)/y):=by
    simp only [Stream.P,Rock.L,scale,point,chart,Shelf.form,Params.t]
    field_simp;ring
  apply sub_nonpos.mp
  rw [he]
  exact mul_nonpos_of_nonneg_of_nonpos
    (mul_nonneg (by linarith only [hy.1]) (sub_nonneg.mpr ((div_le_one hg).mpr ha)))
    (add_nonpos h.down.le (div_nonpos_of_nonneg_of_nonpos (by positivity) hy.2.le))
theorem enough (h:Good p) (ht:p.θ<0) (hp:p.α=0) (ha:0<a) (hv:a≤p.A)
    (hl:0≤lo (scale p a)):Good (scale p a):=by
  have hr:=div_pos ha h.pos
  have hu:Channel.Lane (scale p a):=lane h.toSun ha (mul_pos hr h.away) ht
  apply hu.bay (hu.front hl)
  intro y hy hn
  have hf:Stream.P (scale p a) y<(scale p a).β:=
    (P_scale h.toSun ⟨hy,hn⟩ hv).trans_lt ((mul_lt_mul_of_pos_left
      (ramp h hp ⟨hy,(hn.trans h.pos).le⟩ hn.ne) hr).trans_eq (zeros h.toSun ha).2.symm)
  rw [Stream.force hu.toSun hn.ne,show (scale p a).α=0 from (zeros h.toSun ha).1,zero_mul,sub_zero]
  exact mul_pos_of_neg_of_neg (sub_neg.mpr (hn.trans ha)) (sub_neg.mpr hf)
theorem rate_scale (h:Sun p) (ha:1≤a) (hv:a≤p.A) :
    (1+p.A)^2*a*(p.q*a-p.k)≤(1+a)^2*p.A*(p.q*p.A-p.k):=by
  have hn:0≤(p.A-a)*((p.A*a-1)*p.k+p.q*(p.A+a+2*p.A*a)):=by
    have he:=h.k_pos
    have hf:=h.left
    have hp:=h.pos
    have ht:0≤p.A*a-1:=by linarith only [ha,mul_le_mul_of_nonneg_right (ha.trans hv) (zero_le_one.trans ha)]
    have hu:=sub_nonneg.mpr hv
    positivity
  linarith only [hn]
theorem score_scale (h:Rest p) (ha:1≤a) (hv:a≤p.A) (hs:Ascend.score p≤0):
    Ascend.score (scale p a)≤0:=by
  have hr:=h.toSun.pos
  have he:0<p.A*(1+p.A)^2:=by positivity
  have hu:=mul_le_mul_of_nonneg_right (rate_scale h.toSun ha hv) h.away.le
  have hk:=mul_nonpos_of_nonneg_of_nonpos (show 0≤(1+a)^2*p.A by positivity) hs
  unfold Ascend.score at hk ⊢
  rw [show (scale p a).β=a/p.A*p.β from (zeros h.toSun (zero_lt_one.trans_le ha)).2]
  change (p.q*a-p.k)*(a/p.A*p.β)+p.k*(1+a)^2*p.θ≤0
  apply nonpos_of_mul_nonpos_right _ he
  have hj:p.A*(a/p.A)=a:=by field_simp
  have hb:=congrArg (fun z=>z*(1+p.A)^2*p.β*(p.q*a-p.k)) hj
  linarith only [hu,hk,hb]
end Arch
end Chambers.Ascend.Dune
