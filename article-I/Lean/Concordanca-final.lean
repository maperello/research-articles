-- Consulta de les declaracions citades a l'article (apèndix C). No forma part del paquet CatS-etapes.
import InvarianciaEquivalencia
import TipatgeSR
import ToposLiteral
import ToposElemental
import Visibilitat
import ModificacioCom
import SegonaFonamentacio
import CAFmatriu
import CatStretze
import CatSeleccio
import CatSmodel
import CatSretorn
import CatSclausules
import Nouf56
import Nouo
import CatScomparacio
import CatSfamiliaBlocs
import CatSsenseH2
import CatSmuntatge
import KleeneLiteral
import CatScomprensio
import CatSbonOrdreCM
import CatSdegenerat
import Invariancia
import RevisioEtapa4
set_option pp.fieldNotation false
#check @Fonaments.invariancia
#print axioms Fonaments.invariancia
#check @Fonaments.invarianciaEquivalencia
#print axioms Fonaments.invarianciaEquivalencia
#check @Fonaments.SR.directaTipada
#print axioms Fonaments.SR.directaTipada
#check @Fonaments.Topos.toposLiteral
#print axioms Fonaments.Topos.toposLiteral
#check @Fonaments.sentenciaVisible
#print axioms Fonaments.sentenciaVisible
#check @Fonaments.Modificacio.sentenciaConservada
#print axioms Fonaments.Modificacio.sentenciaConservada
#check @Fonaments.Deu.sepA1
#print axioms Fonaments.Deu.sepA1
#check @Fonaments.Deu.sepA2
#print axioms Fonaments.Deu.sepA2
#check @Fonaments.Deu.sepA5
#print axioms Fonaments.Deu.sepA5
#check @Fonaments.Deu.sepK
#print axioms Fonaments.Deu.sepK
#check @Fonaments.Deu.sepA6
#print axioms Fonaments.Deu.sepA6
#check @Fonaments.Deu.sepA10
#print axioms Fonaments.Deu.sepA10
#check @Fonaments.Deu.sepP
#print axioms Fonaments.Deu.sepP
#check @Fonaments.Deu.sepA11
#print axioms Fonaments.Deu.sepA11
#check @Fonaments.Deu.sepA12
#print axioms Fonaments.Deu.sepA12
#check @Fonaments.Deu.sepSR
#print axioms Fonaments.Deu.sepSR
#check @Fonaments.Deu.independencia
#print axioms Fonaments.Deu.independencia
#check @Fonaments.Deu.consistencia
#print axioms Fonaments.Deu.consistencia
#check @Fonaments.CAF.tipatgeE3
#print axioms Fonaments.CAF.tipatgeE3
#check @Fonaments.Tretze.nouDe
#print axioms Fonaments.Tretze.nouDe
#check @Fonaments.Tretze.separacio
#print axioms Fonaments.Tretze.separacio
#check @Fonaments.CatS.Model.sigmaCat_iff
#print axioms Fonaments.CatS.Model.sigmaCat_iff
#check @Fonaments.CatS.Retorn.exacta
#print axioms Fonaments.CatS.Retorn.exacta
#check @Fonaments.CatS.Retorn.transfereix
#print axioms Fonaments.CatS.Retorn.transfereix
#check @Fonaments.Topos.fibrats
#print axioms Fonaments.Topos.fibrats
#check @Fonaments.Tretze.sepA1
#print axioms Fonaments.Tretze.sepA1
#check @Fonaments.Tretze.sepA2
#print axioms Fonaments.Tretze.sepA2
#check @Fonaments.Tretze.sepA5
#print axioms Fonaments.Tretze.sepA5
#check @Fonaments.Tretze.sepK
#print axioms Fonaments.Tretze.sepK
#check @Fonaments.Tretze.sepF3
#print axioms Fonaments.Tretze.sepF3
#check @Fonaments.Tretze.sepP
#print axioms Fonaments.Tretze.sepP
#check @Fonaments.Tretze.sepD0
#print axioms Fonaments.Tretze.sepD0
#check @Fonaments.Tretze.sepN
#print axioms Fonaments.Tretze.sepN
#check @Fonaments.Tretze.sepAC
#print axioms Fonaments.Tretze.sepAC
#check @Fonaments.Tretze.sepSR
#print axioms Fonaments.Tretze.sepSR
#check @Fonaments.Tretze.sepE1
#print axioms Fonaments.Tretze.sepE1
#check @Fonaments.Tretze.sepE2
#print axioms Fonaments.Tretze.sepE2
#check @Fonaments.Tretze.sepE3Prim
#print axioms Fonaments.Tretze.sepE3Prim
#check @Fonaments.Tretze.independencia
#print axioms Fonaments.Tretze.independencia
#check @Fonaments.Tretze.consistencia
#print axioms Fonaments.Tretze.consistencia
#check @Fonaments.Tretze.clausules
#print axioms Fonaments.Tretze.clausules
#check @Fonaments.CAF.Suficient.redundanciaFons
#print axioms Fonaments.CAF.Suficient.redundanciaFons
#check @Fonaments.CAF.Suficient.zeroNoU
#print axioms Fonaments.CAF.Suficient.zeroNoU
#check @Fonaments.Tretze.teoremaH2
#print axioms Fonaments.Tretze.teoremaH2
#check @Fonaments.Tretze.senseH2DeD0
#print axioms Fonaments.Tretze.senseH2DeD0
#check @Fonaments.Tretze.eleccioG
#print axioms Fonaments.Tretze.eleccioG
#check @Fonaments.Tretze.comparacioBlocs
#print axioms Fonaments.Tretze.comparacioBlocs
#check @Fonaments.Tretze.familiaMinimBlocs
#print axioms Fonaments.Tretze.familiaMinimBlocs
#check @Fonaments.Tretze.acSiiSenseH2
#print axioms Fonaments.Tretze.acSiiSenseH2
#check @Fonaments.Tretze.esquemaSii
#print axioms Fonaments.Tretze.esquemaSii
#check @Fonaments.Tretze.teoremaSenseH2
#print axioms Fonaments.Tretze.teoremaSenseH2
open Fonaments Fonaments.CatS
#check @Fonaments.CatS.Model.terceraCat
#print axioms Fonaments.CatS.Model.terceraCat
#check @Fonaments.CatS.Model.bloc
#print axioms Fonaments.CatS.Model.bloc
#check @separaCat
#print axioms separaCat
#check @equivalenciaDisc
#print axioms equivalenciaDisc
#check @Fonaments.Tretze.reunioBlocs
#print axioms Fonaments.Tretze.reunioBlocs
#check @Fonaments.Tretze.bonOrdreBlocsCM
#print axioms Fonaments.Tretze.bonOrdreBlocsCM
#check @Fonaments.Tretze.separacioTipada
#print axioms Fonaments.Tretze.separacioTipada
#check @Fonaments.Kleene.unicaSentenciaLiteral
#print axioms Fonaments.Kleene.unicaSentenciaLiteral
#check @Fonaments.CatS.Model.blocs
#print axioms Fonaments.CatS.Model.blocs
#check @Fonaments.Deu.base
#print axioms Fonaments.Deu.base
#check @Fonaments.Revisio4.enunciat_buit
#print axioms Fonaments.Revisio4.enunciat_buit
#check @Fonaments.Revisio4.consistencia_no_buida
#print axioms Fonaments.Revisio4.consistencia_no_buida
#check @Fonaments.Revisio4.contra2_no_buit
#print axioms Fonaments.Revisio4.contra2_no_buit
#check @Fonaments.Revisio4.tipus_blocs
#print axioms Fonaments.Revisio4.tipus_blocs
#check @Fonaments.Revisio4.una_instancia
#print axioms Fonaments.Revisio4.una_instancia
#check @Fonaments.Revisio4.copot_suc
#print axioms Fonaments.Revisio4.copot_suc
#check @Fonaments.Revisio4.extensiva_de
#print axioms Fonaments.Revisio4.extensiva_de
#check @Fonaments.Revisio4.teorema59
#print axioms Fonaments.Revisio4.teorema59
#eval Lean.versionString
