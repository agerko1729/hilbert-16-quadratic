import SkiesPoplarGlow261
open Set Filter Function
open scoped Topology
noncomputable section
namespace Chambers.Skies.Median.Haven.Poplar
open Ascend Ascend.Basin
open FourCycles (Params)
open FourCycles.One.Stable (Cross)
open FourCycles.Confinement (HasRay)
open Bautin (model)
open Ascend.Shelf (grade)
variable {v:Deck} {p:Params} {f:Coeff} {x y:ℝ}
local notation "δ" => FourCycles.Confinement.delta
open ChamberWeakBound (X)
open Dune (Rest Sun)
open Larch (Bank Proper Sap Grove)

variable {m:Plane} {I J L R:ℝ}
open FourCycles FourCycles.One.Stable
open FourCycles.Confinement (disk_return horiz)
open Vale (Core Under)

variable {b:ℝ}

open Sycamore (Twin Plot Banked Pass)
variable {g:ℝ→Params} {t s:ℝ} {n:ℝ→Plane}

variable {a r u:ℝ}
open Vale (Pin depth)
open FourCycles.Confinement (Signed)
variable {i:Patch→Plane} {H:Signed (field (model p)) (vertex p)}

open Ash.March (At)
variable {z:Patch}
structure Scene (i:Patch→Plane) (v:Deck) (a s:ℝ) (z:Patch):Prop where
  small:Definite.Small (form z)
  away:0<(form z).β
  opens:side (form z) false
  zero:(form z).field.eval (i z)=0
  pos:0<(i z).2
  smooth:ContinuousAt i z
  sink:depth z<0→(form z).field.trace (i z)<0
  bud:depth z=0→Vale.Bud (form z)∧i z=vertex (form z)
  fit:Bank (form z)→At v z
  brake:Area (form z)→Covers (form z) a s
theorem prepare (h:Mark p) (ht:Bank p) (hv:Proper v p) (hi:Pin p (vertex p) i):
    ∃s>0,∀ᶠz in 𝓝 (code p),Scene i v p.A s z:=by
  obtain ⟨s,hs,hh⟩:=universal h.toArea ht.left ht.down
  obtain ⟨y,hy,hu⟩:=hv.2.1.opens
  have hQ:ContinuousAt (fun z:Patch=>z.1.1) (code p):=by fun_prop
  have hC:ContinuousAt (fun z:Patch=>z.1.2) (code p):=by fun_prop
  have hA:ContinuousAt (fun z:Patch=>z.2.1) (code p):=by fun_prop
  have hK:0<(i (code p)).2:=by rw [hi.point];exact ht.pos
  have hj:=h.toArea.toIndex
  refine ⟨s,hs,?_⟩
  filter_upwards [Index.stays (v:=code p) hj,hQ.eventually_const_lt ht.left,hC.eventually_lt_const ht.down,
    hA.eventually_const_lt ht.pos,(params_cont (v:=code p) hj ht.pos).2.1.eventually_const_lt ht.away,
    (Ash.March.fixed_ct ht.toRest.toSun y).eventually_lt_const hu,hi.trueAt,hi.smooth.continuousAt.snd.eventually_const_lt hK,
    hi.smooth.eventually_analyticAt,Vale.Germ.true_sink h hi,Vale.bud_near h hi,
    Ash.March.holds_near ht (Ash.March.starts ht hv),hh] with z hz hq hc ha hb ho h₀ hp hf hT hW hd he
  exact ⟨⟨ha,hq,hz.k_pos,hc,hz.theta⟩,hb,⟨y,hy,ho⟩,h₀,hp,hf.continuousAt,fun hv=>(hT hv).2,hW,hd,he⟩
namespace Scene
variable (h:Scene i v a s z)
include h
theorem plot (hg:Area (form z)):Plot (form z) (i z):=⟨hg,h.small.q,h.small.C,h.zero,h.pos,h.opens⟩
theorem strong (hu:Glow (form z) (i z) J) (hd:depth z<0):Plot (form z) (i z):=by
  obtain ⟨x,hx,hx'⟩:=hu.hit h.zero h.pos
  exact h.plot (Sycamore.emerge h.small h.away.le hx (h.sink hd) hx')
theorem last (hu:Glow (form z) (i z) J) (hd:depth z=0):
    Mark (form z) ∧ Grove (Ash.March.matchAt v z) (form z):=by
  obtain ⟨hb,hm⟩:=h.bud hd
  obtain ⟨x,hx,hx'⟩:=hu.hit h.zero h.pos
  rw [hm] at hx hx'
  have he:Area (form z):=necessary h.small hb.pole h.away hb.zero hb.pos (fun e=>(Birch.up e hx).not_ge hx')
  have hk:Mark (form z):=⟨he,hb.pole⟩
  have hB:Bank (form z):=⟨⟨(h.plot he).sun,hb.pole,h.away,hb.positive⟩,Vale.X_pos he⟩
  exact ⟨hk,hB,h.fit hB,Or.inr ⟨he.theta,he.high⟩,Vale.Contact.grows ⟨x,hx,hx'⟩ hk⟩
end Scene
end Chambers.Skies.Median.Haven.Poplar