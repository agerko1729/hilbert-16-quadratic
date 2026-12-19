import SkiesHavenPosture261
open Set Filter Function
open scoped Topology
noncomputable section
namespace Chambers.Skies.Median.Haven
open Chambers.Affine Trine
open Offset (Raw)
open FourCycles (Params)
namespace Deck
variable (v:Deck) {r:Raw} (W:(Tests.chart r).Roots)
theorem reproduce (hq:v.q=r.q) (hb:v.B=r.B) (hc:v.C=r.C) (hs:v.s=W.s):
    v.raw W.params=r:=by
  have hn:=W.hs.ne'
  have hi:r.B≠0:=W.B_ne
  have hv:1+2*r.q≠0:=by rw [←hq];linarith only [v.tilt]
  have hg:(1+2*r.q)*r.g=r.B*W.s*W.r:=W.prod
  have hd:r.d=r.B*(W.s-W.r):=W.sum
  have he:(r.B*W.s)*W.s*((W.r/W.s)/(1+2*r.q))=r.g:=by field_simp;linarith only [hg]
  have ht:r.B*W.s*(1-W.r/W.s)=r.d:=by rw [hd];field_simp
  have hu:r.B*W.s*r.B*(r.e/(r.B^2*W.s))=r.e:=by field_simp
  have hz:(r.B*W.s)^2*(r.j/(r.B*W.s)^2)=r.j:=by field_simp
  unfold raw T
  rw [hq,hb,hc,hs]
  change (⟨r.q,r.B,r.C,r.B*W.s*(1-W.r/W.s),r.B*W.s*r.B*(r.e/(r.B^2*W.s)),(r.B*W.s)^2*(r.j/(r.B*W.s)^2),
    (r.B*W.s)*W.s*((W.r/W.s)/(1+2*r.q))⟩:Raw)=r
  rw [ht,hu,hz,he]
end Deck
end Chambers.Skies.Median.Haven
namespace Chambers.Skies.Median.Pole.Shore
open Chambers.Affine Trine
open FourCycles (Params)
variable {w:Data} {p:Pole w} (h:p.Shore)
include h
open Haven
def deck:Deck:=⟨w.k,p.tilt,h.ray.s,h.h.k,h.incl,p.short h.h,h.ray.hs⟩
theorem initial_B (ho:p.σ=1):h.deck.B=p.raw.B:=by simp [Deck.B,deck,raw,ho]
theorem initial_fit (ho:p.σ=1):h.deck.fit h.par:=by
  refine ⟨rfl,?_⟩;rw [h.initial_B ho];rfl
theorem initial_raw (ho:p.σ=1):h.deck.raw h.par=p.raw:=h.deck.reproduce h.ray rfl (h.initial_B ho) rfl rfl
theorem initial_J (ho:p.σ=1):h.deck.J h.par=p.J:=by
  rw [Deck.J,h.initial_raw ho];simp only [deck,raw,ho,one_mul];ring
theorem initial_H (ho:p.σ=1):h.deck.H h.par=p.H:=by
  rw [Deck.H,h.initial_raw ho,h.initial_J ho];simp only [deck,raw];ring
theorem initial_L (ho:p.σ=1):h.deck.L h.par=p.l:=by
  rw [Deck.L,h.initial_raw ho,h.initial_H ho,h.initial_J ho];simp only [deck,raw,ho,one_mul];ring
theorem initial_pos (ho:p.σ=1):0<h.deck.L h.par:=by
  rw [h.initial_L ho];simpa only [ho,one_mul] using p.large h.h
end Chambers.Skies.Median.Pole.Shore