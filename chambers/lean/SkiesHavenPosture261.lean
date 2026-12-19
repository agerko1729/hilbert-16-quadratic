import SkiesHavenDeck261
open Set Filter Function
open scoped Topology
noncomputable section
namespace Chambers.Skies.Median.Haven
open Chambers.Affine Trine
open Offset (Raw)
open FourCycles (Params)
namespace Deck
variable (v:Deck) (p:Params)
open Chart
theorem speed (m:Plane):
    vel (v.raw p).make m=
      (v.q*(m.1+v.K*m.2-v.J p)^2+(v.H p-m.2)*(m.1+v.K*m.2-v.J p)
      +v.L p-v.K*(m.1*m.2+(v.raw p).g),m.1*m.2+(v.raw p).g):=by
  change vel (rect _ _ _ _ _ _ _) _=_
  rw [rect_vel]
  unfold L H J
  change (v.q*m.1^2+v.B*m.1*m.2+v.C*m.2^2+(v.raw p).d*m.1+(v.raw p).e*m.2+(v.raw p).j,m.1*m.2+(v.raw p).g)=_
  refine Prod.ext ?_ rfl
  dsimp only [B,C];ring
theorem old (m:Plane):
    vel (v.invert p).make m=
      (v.z p*(m.1*m.2+1)-((v.map p m).1*(v.map p m).2+(v.raw p).g),m.1*m.2+1):=by
  change vel (rect _ _ _ _ _ _ _) _=_
  rw [rect_vel,v.view]
  refine Prod.ext ?_ rfl
  dsimp only [invert,A,left,j,z];ring
theorem posture (hl:v.L p≠0):Pushes (v.M p) (v.shift p) (v.invert p).make (v.raw p).make:=by
  apply Binest.push_vel ((v.direct p).trans_ne hl)
  intro m
  change vel _ (v.map p m)=_
  rw [v.speed,v.ascent,v.old]
  have he:v.H p-(v.map p m).2=m.1-v.z p*m.2:=by rw [v.view];dsimp;ring
  rw [he]
  unfold act M j z
  ext <;>dsimp <;>ring
def normalize (_h:v.fit p) (ha:0<p.A):(Tests.chart (v.raw p)).Roots where
  r:=v.s*p.A
  s:=v.s
  hr:=mul_pos v.hs ha
  hs:=v.hs
  B_ne:=v.negative.ne
  sum:=by change (v.raw p).d=v.B*(v.s-v.s*p.A);dsimp [raw,T];ring
  prod:=by
    change (1+2*v.q)*(v.raw p).g=v.B*v.s*(v.s*p.A)
    have he:1+2*v.q≠0:=by linarith only [v.tilt]
    dsimp only [raw,T];field_simp
theorem exact_model (h:v.fit p) (ha:0<p.A):(v.normalize p h ha).params=p:=by
  change (⟨v.q,v.C/v.B^2,v.s*p.A/v.s,(v.raw p).e/(v.B^2*v.s),(v.raw p).j/(v.B*v.s)^2⟩:Params)=p
  have ht:(v.raw p).e/(v.B^2*v.s)=p.e:=by dsimp [raw,T];field_simp [v.negative.ne,v.hs.ne']
  have hi:(v.raw p).j/(v.B*v.s)^2=p.j:=mul_div_cancel_left₀ _ (pow_ne_zero _ v.clock.ne)
  rw [ht,hi,h.1,h.2,mul_div_cancel_left₀ _ v.hs.ne']
end Deck
end Chambers.Skies.Median.Haven