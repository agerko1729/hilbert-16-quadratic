import PairsBirth261

/-! Preserve the unperturbed data as well as the splitting
for each of the explicit third-order witnesses. -/
noncomputable section
namespace Chambers.Pairs
variable {p : Params} {q : Profile}

structure ThirdOrder (p : Params) (q : Profile) : Prop where
  clean : Hopf.Clean (F p) 0
  second : Hopf.second (F p) 0=0
  third : Hopf.third (F p) 0<0
  row : Hopf.lifted (F p)=q

theorem ThirdOrder.gives (h : ThirdOrder p q) : Birth p q 3 :=
  triple h.clean h.second h.third h.row
end Chambers.Pairs
